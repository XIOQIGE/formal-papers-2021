module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Dang Quang Long, "A unified
   approach to study the existence and numerical solution of functional differential equation",
   arXiv:2101.09519 (v1), https://arxiv.org/abs/2101.09519. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09519.Defs
public import PaperLib.Analysis.ODE.ThirdOrderBVP.Quadrature

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# `C²` Iterate Regularity and Uniform `O(h²)` Trapezoidal Quadrature

Formalization of Proposition 2 (``), Proposition 3 (``), and the Remark
(`\eqref{eq:p3.1a}`–`\eqref{eq:p3.2a}`) from Section 3 of
`Preprint_Paper2.tex` (`arXiv:2101.09519v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Proposition 2 (``, `C²` regularity of continuous iterates)**:
  - `Papers.arxiv_2101_09519.defaultPsi0_contDiffOn_of_contDiffOn`,
    `Papers.arxiv_2101_09519.defaultPsi0_contDiffOn`: `C²([0, a])` regularity of the initial
    iterate `ψ₀(t) = f(t, 0, 0)`.
  - `Papers.arxiv_2101_09519.contDiffOn_bvpSolution_add_three`,
    `Papers.arxiv_2101_09519.contDiffOn_two_bvpSolution`,
    `Papers.arxiv_2101_09519.contDiffOn_two_fdeOp_of_contDiffOn`: single-step regularity gains
    for `bvpSolution` (`C^{n+3}`) and composition regularity for `fdeOp` (`C²`).
  - `Papers.arxiv_2101_09519.prop2_contDiffOn_iterates`,
    `Papers.arxiv_2101_09519.prop2_contDiffOn_iterates_of_contDiff`,
    `Papers.arxiv_2101_09519.prop2_contDiffOn_defaultIterates_of_contDiff`: domain-restricted and
    global `C²` regularity of `contPsi`, `contV`, and `C⁵` (`C²`) regularity of `contU`.
* **Proposition 3 (``, uniform `O(h²)` trapezoidal quadrature)**:
  - `Papers.arxiv_2101_09519.prop3_greenOp_grid_and_delay`: uniform `O((a / N)²)` error bounds
    for `discGreenOp` against `greenOp` at grid nodes `t_i = gridNode a N i` (`\eqref{eq:p3.1}`)
    and delayed nodes `ξ_i = φ(t_i)` (`\eqref{eq:p3.2}`).
  - `Papers.arxiv_2101_09519.prop3_greenOp_uniform`: uniform-in-`ψ` error bound parameterized by
    the `C⁰`, `C¹`, and `C²` suprema of `ψ`.
* **Remark after Proposition 3 (`\eqref{eq:p3.1a}`–`\eqref{eq:p3.2a}`, `|G|` quadrature)**:
  - `Papers.arxiv_2101_09519.remark_prop3_absGreen_mul`,
    `Papers.arxiv_2101_09519.remark_prop3_absGreen_mul_uniform`: uniform `O((a / N)²)`
    trapezoidal error bounds for `∫_0^a |G(t, s)| ψ(s) ds` at `t = t_i` and `t = ξ_i`.
  - `Papers.arxiv_2101_09519.remark_prop3_greenL1Norm_grid_and_delay`,
    `Papers.arxiv_2101_09519.remark_prop3_trapSum_absGreen_le`: uniform `O((a / N)²)` quadrature
    error for `greenL1Norm` and uniform discrete `L¹` bound `greenL1Bound B a + C * (a / N) ^ 2`.

## Source correspondence

`Preprint_Paper2.tex` (`arXiv:2101.09519v1`):
* Proposition 2 (``): `Papers.arxiv_2101_09519.prop2_contDiffOn_iterates`,
  `Papers.arxiv_2101_09519.prop2_contDiffOn_iterates_of_contDiff`,
  `Papers.arxiv_2101_09519.prop2_contDiffOn_defaultIterates_of_contDiff`.
* Proposition 3 (``, `\eqref{eq:p3.1}`–`\eqref{eq:p3.2}`):
  `Papers.arxiv_2101_09519.prop3_greenOp_grid_and_delay`,
  `Papers.arxiv_2101_09519.prop3_greenOp_uniform`.
* Remark (`\eqref{eq:p3.1a}`–`\eqref{eq:p3.2a}`):
  `Papers.arxiv_2101_09519.remark_prop3_absGreen_mul`,
  `Papers.arxiv_2101_09519.remark_prop3_greenL1Norm_grid_and_delay`,
  `Papers.arxiv_2101_09519.remark_prop3_trapSum_absGreen_le`.
-/

@[expose] public section

namespace Papers.arxiv_2101_09519

open Set intervalIntegral ODE.ThirdOrderBVP

/-! ### 1. Proposition 2 (``): `C²` Regularity of Continuous Iterates -/

/-- If `f` is `C²` on `U ⊆ ℝ × ℝ × ℝ` and `(t, 0, 0) ∈ U` for all `t ∈ [0, a]`, then the default
initial iterate `defaultPsi0 f t = f t 0 0` is `C²` on `[0, a]`. -/
theorem defaultPsi0_contDiffOn_of_contDiffOn {a : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ × ℝ)} (hf : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) U)
    (h0 : ∀ t ∈ Icc 0 a, (t, (0 : ℝ), (0 : ℝ)) ∈ U) :
    ContDiffOn ℝ 2 (defaultPsi0 f) (Icc 0 a) := by
  have hfun : defaultPsi0 f =
      (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∘ (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) :=
    funext (defaultPsi0_def f)
  have hγ : ContDiff ℝ 2 (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) :=
    contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
  rw [hfun]
  exact hf.comp hγ.contDiffOn h0

/-- Global specialization of `defaultPsi0_contDiffOn_of_contDiffOn`: if `f` is globally `C²` on
`ℝ × ℝ × ℝ`, then `defaultPsi0 f` is `C²` on `[0, a]`. -/
theorem defaultPsi0_contDiffOn {a : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)) :
    ContDiffOn ℝ 2 (defaultPsi0 f) (Icc 0 a) :=
  defaultPsi0_contDiffOn_of_contDiffOn (U := univ) hf.contDiffOn fun _ _ ↦ trivial

/-- Higher regularity of `bvpSolution`: if `0 < a` and `ψ ∈ C^n([0, a])` (`n : ℕ`), then
`bvpSolution B a b ψ ∈ C^{n + 3}([0, a])`. -/
theorem contDiffOn_bvpSolution_add_three {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (b : Fin 3 → ℝ) {n : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ n ψ (Icc 0 a)) :
    ContDiffOn ℝ (n + 3) (bvpSolution B a b ψ) (Icc 0 a) := by
  have hfun : bvpSolution B a b ψ = fun t ↦ boundaryPoly B a b t + greenOp B a ψ t :=
    funext (bvpSolution_def B a b ψ)
  rw [hfun]
  have hbp : ContDiffOn ℝ (n + 3) (boundaryPoly B a b) (Icc 0 a) := by
    simpa using (contDiff_boundaryPoly (n := n + 3) B a b).contDiffOn
  exact hbp.add (contDiffOn_greenOp_add_three ha hψ)

/-- `C²([0, a])` regularity of `bvpSolution B a b ψ` when `0 < a` and `ψ ∈ C²([0, a])`. -/
theorem contDiffOn_two_bvpSolution {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (b : Fin 3 → ℝ) {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Icc 0 a)) :
    ContDiffOn ℝ 2 (bvpSolution B a b ψ) (Icc 0 a) :=
  (contDiffOn_three_bvpSolution ha b hψ.continuousOn).of_le (by norm_num)

/-- `C²([0, a])` regularity of the delayed composition `t ↦ bvpSolution B a b ψ (φ t)` when
`0 < a`, `φ ∈ C²([0, a])` maps `[0, a]` into `[0, a]`, and `ψ ∈ C²([0, a])`. -/
theorem contDiffOn_two_bvpSolution_comp {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (b : Fin 3 → ℝ) {φ ψ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 a))
    (hφ_maps : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a) (hψ : ContDiffOn ℝ 2 ψ (Icc 0 a)) :
    ContDiffOn ℝ 2 (fun t ↦ bvpSolution B a b ψ (φ t)) (Icc 0 a) :=
  (contDiffOn_two_bvpSolution ha b hψ).comp hφ hφ_maps

/-- Single-step `C²([0, a])` invariance of the nonlinear fixed-point operator `fdeOp` on a domain
`U ⊆ ℝ × ℝ × ℝ`. -/
theorem contDiffOn_two_fdeOp_of_contDiffOn {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (b : Fin 3 → ℝ) {f : ℝ → ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hf : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) U)
    {φ ψ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 a))
    (hφ_maps : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a) (hψ : ContDiffOn ℝ 2 ψ (Icc 0 a))
    (hmaps : ∀ t ∈ Icc 0 a, (t, bvpSolution B a b ψ t, bvpSolution B a b ψ (φ t)) ∈ U) :
    ContDiffOn ℝ 2 (fdeOp B a b f φ ψ) (Icc 0 a) := by
  have hfun : fdeOp B a b f φ ψ =
      (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∘
        (fun t ↦ (t, bvpSolution B a b ψ t, bvpSolution B a b ψ (φ t))) :=
    funext (fdeOp_def B a b f φ ψ)
  have hγ : ContDiffOn ℝ 2
      (fun t ↦ (t, bvpSolution B a b ψ t, bvpSolution B a b ψ (φ t))) (Icc 0 a) :=
    contDiffOn_id.prodMk
      ((contDiffOn_two_bvpSolution ha b hψ).prodMk
        (contDiffOn_two_bvpSolution_comp ha b hφ hφ_maps hψ))
  rw [hfun]
  exact hf.comp hγ hmaps

/-- **Proposition 2 (``)** on a domain `U ⊆ ℝ × ℝ × ℝ`: if `0 < a`, `f` is `C²` on `U`,
`φ ∈ C²([0, a])` maps `[0, a]` into `[0, a]`, `ψ₀ ∈ C²([0, a])`, and every iterate trajectory
`(t, u_k(t), v_k(t))` remains in `U` for `t ∈ [0, a]`, then for every `k : ℕ`,
`contPsi ... k ∈ C²([0, a])`, `contU ... k ∈ C⁵([0, a])` (hence `C²([0, a])`), and
`contV ... k ∈ C²([0, a])`. -/
theorem prop2_contDiffOn_iterates {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (b : Fin 3 → ℝ) {f : ℝ → ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hf : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) U)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 a))
    (hφ_maps : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    {ψ₀ : ℝ → ℝ} (hψ₀ : ContDiffOn ℝ 2 ψ₀ (Icc 0 a))
    (hU : ∀ k : ℕ, ∀ t ∈ Icc 0 a, (t, contU B a b f φ ψ₀ k t, contV B a b f φ ψ₀ k t) ∈ U) :
    ∀ k : ℕ,
      ContDiffOn ℝ 2 (contPsi B a b f φ ψ₀ k) (Icc 0 a) ∧
      ContDiffOn ℝ 5 (contU B a b f φ ψ₀ k) (Icc 0 a) ∧
      ContDiffOn ℝ 2 (contU B a b f φ ψ₀ k) (Icc 0 a) ∧
      ContDiffOn ℝ 2 (contV B a b f φ ψ₀ k) (Icc 0 a) := by
  have hpsi : ∀ k : ℕ, ContDiffOn ℝ 2 (contPsi B a b f φ ψ₀ k) (Icc 0 a) := by
    intro k
    induction k with
    | zero => exact hψ₀
    | succ k ih =>
      rw [contPsi_succ]
      exact contDiffOn_two_fdeOp_of_contDiffOn ha b hf hφ hφ_maps ih (hU k)
  intro k
  have hu5 : ContDiffOn ℝ 5 (contU B a b f φ ψ₀ k) (Icc 0 a) := by
    have hu_eq : contU B a b f φ ψ₀ k = bvpSolution B a b (contPsi B a b f φ ψ₀ k) :=
      funext (contU_def B a b f φ ψ₀ k)
    rw [hu_eq]
    exact contDiffOn_bvpSolution_add_three ha b (hpsi k)
  have hv2 : ContDiffOn ℝ 2 (contV B a b f φ ψ₀ k) (Icc 0 a) := by
    have hv_eq : contV B a b f φ ψ₀ k =
        fun t ↦ bvpSolution B a b (contPsi B a b f φ ψ₀ k) (φ t) :=
      funext (contV_eq_bvpSolution B a b f φ ψ₀ k)
    rw [hv_eq]
    exact contDiffOn_two_bvpSolution_comp ha b hφ hφ_maps (hpsi k)
  exact ⟨hpsi k, hu5, hu5.of_le (by norm_num), hv2⟩

/-- Global specialization of **Proposition 2 (``)** when `f` is `C²` on all of
`ℝ × ℝ × ℝ`. -/
theorem prop2_contDiffOn_iterates_of_contDiff {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    (b : Fin 3 → ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 a))
    (hφ_maps : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    {ψ₀ : ℝ → ℝ} (hψ₀ : ContDiffOn ℝ 2 ψ₀ (Icc 0 a)) :
    ∀ k : ℕ,
      ContDiffOn ℝ 2 (contPsi B a b f φ ψ₀ k) (Icc 0 a) ∧
      ContDiffOn ℝ 5 (contU B a b f φ ψ₀ k) (Icc 0 a) ∧
      ContDiffOn ℝ 2 (contU B a b f φ ψ₀ k) (Icc 0 a) ∧
      ContDiffOn ℝ 2 (contV B a b f φ ψ₀ k) (Icc 0 a) :=
  prop2_contDiffOn_iterates ha b (U := univ) hf.contDiffOn hφ hφ_maps hψ₀ fun _ _ _ ↦ trivial

/-- Global specialization of **Proposition 2 (``)** starting from the default initial
iterate `ψ₀ = defaultPsi0 f` (`\eqref{iter1c}`). -/
theorem prop2_contDiffOn_defaultIterates_of_contDiff {B : Fin 3 → BoundaryFunctional} {a : ℝ}
    (ha : 0 < a) (b : Fin 3 → ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 a))
    (hφ_maps : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a) :
    ∀ k : ℕ,
      ContDiffOn ℝ 2 (contPsi B a b f φ (defaultPsi0 f) k) (Icc 0 a) ∧
      ContDiffOn ℝ 5 (contU B a b f φ (defaultPsi0 f) k) (Icc 0 a) ∧
      ContDiffOn ℝ 2 (contU B a b f φ (defaultPsi0 f) k) (Icc 0 a) ∧
      ContDiffOn ℝ 2 (contV B a b f φ (defaultPsi0 f) k) (Icc 0 a) :=
  prop2_contDiffOn_iterates_of_contDiff ha b hf hφ hφ_maps (defaultPsi0_contDiffOn hf)

/-! ### 2. Proposition 3 (``): Uniform `O(h²)` Trapezoidal Quadrature -/

/-- **Proposition 3 (``, `\eqref{eq:p3.1}`–`\eqref{eq:p3.2}`)**: for `0 < a`,
`φ : [0, a] → [0, a]`, and `ψ ∈ C²([0, a])`, there exists a constant `C ≥ 0` independent of `N > 0`
and `i ≤ N` such that `discGreenOp` approximates `greenOp` to order `O((a / N)²)` both at grid
nodes `t_i = gridNode a N i` (`\eqref{eq:p3.1}`) and at delayed nodes `ξ_i = φ(t_i)`
(`\eqref{eq:p3.2}`). -/
theorem prop3_greenOp_grid_and_delay {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {φ : ℝ → ℝ} (hφ : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Icc 0 a)) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ i ≤ N,
      |greenOp B a ψ (gridNode a N i) -
          discGreenOp B a N (gridNode a N i) (fun j ↦ ψ (gridNode a N j))| ≤
        C * (a / N) ^ 2 ∧
      |greenOp B a ψ (φ (gridNode a N i)) -
          discGreenOp B a N (φ (gridNode a N i)) (fun j ↦ ψ (gridNode a N j))| ≤
        C * (a / N) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_const_greenOp_sub_compositeTrapezoidal_of_contDiffOn B ha hψ
  refine ⟨C, hC, fun {N} hN i hi ↦ ?_⟩
  have hti : gridNode a N i ∈ Icc 0 a := gridNode_mem_Icc ha.le hN hi
  have hξi : φ (gridNode a N i) ∈ Icc 0 a := hφ (gridNode a N i) hti
  have hdisc : ∀ t : ℝ, discGreenOp B a N t (fun j ↦ ψ (gridNode a N j)) =
      compositeTrapezoidal (fun s ↦ greenKernel B a t s * ψ s) 0 a N := fun t ↦
    discGreenOp_eq_compositeTrapezoidal B a hN t fun _ _ ↦ rfl
  rw [hdisc, hdisc]
  exact ⟨hbound hN (gridNode a N i) hti, hbound hN (φ (gridNode a N i)) hξi⟩

/-- Uniform-in-`ψ` version of **Proposition 3 (``)**: for `0 < a` and
`φ : [0, a] → [0, a]`, there exists `C ≥ 0` depending only on `B` and `a` such that for all `N > 0`,
`i ≤ N`, and `ψ ∈ C²([0, a])` bounded with its first two derivatives on `[0, a]` by
`M₀ψ, M₁ψ, M₂ψ`, the quadrature errors at `t_i = gridNode a N i` and `ξ_i = φ(t_i)` are bounded by
`C * (M₀ψ + M₁ψ + M₂ψ) * (a / N) ^ 2`. -/
theorem prop3_greenOp_uniform {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {φ : ℝ → ℝ} (hφ : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ i ≤ N, ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 2 ψ (Icc 0 a) →
      ∀ M₀ψ M₁ψ M₂ψ : ℝ,
        (∀ s ∈ Icc 0 a, |ψ s| ≤ M₀ψ) →
        (∀ s ∈ Icc 0 a, |iteratedDerivWithin 1 ψ (Icc 0 a) s| ≤ M₁ψ) →
        (∀ s ∈ Icc 0 a, |iteratedDerivWithin 2 ψ (Icc 0 a) s| ≤ M₂ψ) →
        |greenOp B a ψ (gridNode a N i) -
            discGreenOp B a N (gridNode a N i) (fun j ↦ ψ (gridNode a N j))| ≤
          C * (M₀ψ + M₁ψ + M₂ψ) * (a / N) ^ 2 ∧
        |greenOp B a ψ (φ (gridNode a N i)) -
            discGreenOp B a N (φ (gridNode a N i)) (fun j ↦ ψ (gridNode a N j))| ≤
          C * (M₀ψ + M₁ψ + M₂ψ) * (a / N) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_const_greenOp_sub_compositeTrapezoidal_le B ha
  refine ⟨C, hC, fun {N} hN i hi ψ hψ M₀ψ M₁ψ M₂ψ hM₀ψ hM₁ψ hM₂ψ ↦ ?_⟩
  have hti : gridNode a N i ∈ Icc 0 a := gridNode_mem_Icc ha.le hN hi
  have hξi : φ (gridNode a N i) ∈ Icc 0 a := hφ (gridNode a N i) hti
  have hdisc : ∀ t : ℝ, discGreenOp B a N t (fun j ↦ ψ (gridNode a N j)) =
      compositeTrapezoidal (fun s ↦ greenKernel B a t s * ψ s) 0 a N := fun t ↦
    discGreenOp_eq_compositeTrapezoidal B a hN t fun _ _ ↦ rfl
  rw [hdisc, hdisc]
  exact ⟨hbound hN (gridNode a N i) hti ψ hψ M₀ψ M₁ψ M₂ψ hM₀ψ hM₁ψ hM₂ψ,
    hbound hN (φ (gridNode a N i)) hξi ψ hψ M₀ψ M₁ψ M₂ψ hM₀ψ hM₁ψ hM₂ψ⟩

/-! ### 3. Remark after Proposition 3 (`\eqref{eq:p3.1a}`–`\eqref{eq:p3.2a}`): `|G|` Quadrature -/

/-- Uniform-in-`ψ` version of the **Remark after Proposition 3
(`\eqref{eq:p3.1a}`–`\eqref{eq:p3.2a}`)**: for `0 < a` and `φ : [0, a] → [0, a]`, there exists
`C ≥ 0` depending only on `B` and `a` such that for all `N > 0`, `i ≤ N`, and `ψ ∈ C²([0, a])`
bounded with its first two derivatives on `[0, a]` by `M₀ψ, M₁ψ, M₂ψ`, the trapezoidal quadrature
errors for `∫_0^a |G(t, s)| ψ(s) ds` at `t = gridNode a N i` (`\eqref{eq:p3.1a}`) and
`t = φ(gridNode a N i)` (`\eqref{eq:p3.2a}`) are bounded by
`C * (M₀ψ + M₁ψ + M₂ψ) * (a / N) ^ 2`. -/
theorem remark_prop3_absGreen_mul_uniform {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {φ : ℝ → ℝ} (hφ : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ i ≤ N, ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 2 ψ (Icc 0 a) →
      ∀ M₀ψ M₁ψ M₂ψ : ℝ,
        (∀ s ∈ Icc 0 a, |ψ s| ≤ M₀ψ) →
        (∀ s ∈ Icc 0 a, |iteratedDerivWithin 1 ψ (Icc 0 a) s| ≤ M₁ψ) →
        (∀ s ∈ Icc 0 a, |iteratedDerivWithin 2 ψ (Icc 0 a) s| ≤ M₂ψ) →
        |(∫ s in (0 : ℝ)..a, |greenKernel B a (gridNode a N i) s| * ψ s) -
            trapSum (fun s ↦ |greenKernel B a (gridNode a N i) s| * ψ s) a N| ≤
          C * (M₀ψ + M₁ψ + M₂ψ) * (a / N) ^ 2 ∧
        |(∫ s in (0 : ℝ)..a, |greenKernel B a (φ (gridNode a N i)) s| * ψ s) -
            trapSum (fun s ↦ |greenKernel B a (φ (gridNode a N i)) s| * ψ s) a N| ≤
          C * (M₀ψ + M₁ψ + M₂ψ) * (a / N) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_const_absGreen_mul_sub_compositeTrapezoidal_le B ha
  refine ⟨C, hC, fun {N} hN i hi ψ hψ M₀ψ M₁ψ M₂ψ hM₀ψ hM₁ψ hM₂ψ ↦ ?_⟩
  have hti : gridNode a N i ∈ Icc 0 a := gridNode_mem_Icc ha.le hN hi
  have hξi : φ (gridNode a N i) ∈ Icc 0 a := hφ (gridNode a N i) hti
  rw [trapSum_eq_compositeTrapezoidal _ a hN, trapSum_eq_compositeTrapezoidal _ a hN]
  exact ⟨hbound hN (gridNode a N i) hti ψ hψ M₀ψ M₁ψ M₂ψ hM₀ψ hM₁ψ hM₂ψ,
    hbound hN (φ (gridNode a N i)) hξi ψ hψ M₀ψ M₁ψ M₂ψ hM₀ψ hM₁ψ hM₂ψ⟩

/-- **Remark after Proposition 3 (`\eqref{eq:p3.1a}`–`\eqref{eq:p3.2a}`)**: for `0 < a`,
`φ : [0, a] → [0, a]`, and `ψ ∈ C²([0, a])`, there exists `C ≥ 0` independent of `N > 0` and
`i ≤ N` such that `trapSum` approximates `∫_0^a |G(t, s)| ψ(s) ds` to order `O((a / N)²)` both at
`t = gridNode a N i` (`\eqref{eq:p3.1a}`) and at `t = φ(gridNode a N i)` (`\eqref{eq:p3.2a}`). -/
theorem remark_prop3_absGreen_mul {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {φ : ℝ → ℝ} (hφ : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Icc 0 a)) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ i ≤ N,
      |(∫ s in (0 : ℝ)..a, |greenKernel B a (gridNode a N i) s| * ψ s) -
          trapSum (fun s ↦ |greenKernel B a (gridNode a N i) s| * ψ s) a N| ≤
        C * (a / N) ^ 2 ∧
      |(∫ s in (0 : ℝ)..a, |greenKernel B a (φ (gridNode a N i)) s| * ψ s) -
          trapSum (fun s ↦ |greenKernel B a (φ (gridNode a N i)) s| * ψ s) a N| ≤
        C * (a / N) ^ 2 := by
  obtain ⟨C₀, hC₀, hbound⟩ := remark_prop3_absGreen_mul_uniform ha hφ
  have hud : UniqueDiffOn ℝ (Icc 0 a) := uniqueDiffOn_Icc ha
  have hne : (Icc (0 : ℝ) a).Nonempty := ⟨0, left_mem_Icc.mpr ha.le⟩
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn hne hψ.continuousOn.abs
  obtain ⟨s₁, _, hs₁⟩ := isCompact_Icc.exists_isMaxOn hne
    (hψ.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hud).abs
  obtain ⟨s₂, _, hs₂⟩ := isCompact_Icc.exists_isMaxOn hne
    (hψ.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hud).abs
  let M₀ψ : ℝ := |ψ s₀|
  let M₁ψ : ℝ := |iteratedDerivWithin 1 ψ (Icc 0 a) s₁|
  let M₂ψ : ℝ := |iteratedDerivWithin 2 ψ (Icc 0 a) s₂|
  have hsum_nn : 0 ≤ M₀ψ + M₁ψ + M₂ψ := by
    dsimp [M₀ψ, M₁ψ, M₂ψ]
    positivity
  refine ⟨C₀ * (M₀ψ + M₁ψ + M₂ψ), mul_nonneg hC₀ hsum_nn, fun {N} hN i hi ↦ ?_⟩
  simpa only [mul_assoc] using hbound hN i hi ψ hψ M₀ψ M₁ψ M₂ψ hs₀ hs₁ hs₂

/-- Uniform `O((a / N)²)` trapezoidal quadrature error for `greenL1Norm` at grid nodes
`t_i = gridNode a N i` and delayed nodes `ξ_i = φ(t_i)`. -/
theorem remark_prop3_greenL1Norm_grid_and_delay {B : Fin 3 → BoundaryFunctional} {a : ℝ}
    (ha : 0 < a) {φ : ℝ → ℝ} (hφ : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ i ≤ N,
      |greenL1Norm B a (gridNode a N i) -
          trapSum (fun s ↦ |greenKernel B a (gridNode a N i) s|) a N| ≤
        C * (a / N) ^ 2 ∧
      |greenL1Norm B a (φ (gridNode a N i)) -
          trapSum (fun s ↦ |greenKernel B a (φ (gridNode a N i)) s|) a N| ≤
        C * (a / N) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_const_greenL1Norm_sub_compositeTrapezoidal_le B ha
  refine ⟨C, hC, fun {N} hN i hi ↦ ?_⟩
  have hti : gridNode a N i ∈ Icc 0 a := gridNode_mem_Icc ha.le hN hi
  have hξi : φ (gridNode a N i) ∈ Icc 0 a := hφ (gridNode a N i) hti
  rw [trapSum_eq_compositeTrapezoidal _ a hN, trapSum_eq_compositeTrapezoidal _ a hN]
  exact ⟨hbound hN (gridNode a N i) hti, hbound hN (φ (gridNode a N i)) hξi⟩

/-- Discrete `L¹` trapezoidal stability bound from the **Remark after Proposition 3**: for `0 < a`
and `φ : [0, a] → [0, a]`, there exists `C ≥ 0` independent of `N > 0` and `i ≤ N` such that
`trapSum (fun s ↦ |greenKernel B a t s|) a N ≤ greenL1Bound B a + C * (a / N) ^ 2` at both
`t = gridNode a N i` and `t = φ(gridNode a N i)`. -/
theorem remark_prop3_trapSum_absGreen_le {B : Fin 3 → BoundaryFunctional} {a : ℝ} (ha : 0 < a)
    {φ : ℝ → ℝ} (hφ : ∀ t ∈ Icc 0 a, φ t ∈ Icc 0 a) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ i ≤ N,
      trapSum (fun s ↦ |greenKernel B a (gridNode a N i) s|) a N ≤
        greenL1Bound B a + C * (a / N) ^ 2 ∧
      trapSum (fun s ↦ |greenKernel B a (φ (gridNode a N i)) s|) a N ≤
        greenL1Bound B a + C * (a / N) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_const_compositeTrapezoidal_abs_greenKernel_le B ha
  refine ⟨C, hC, fun {N} hN i hi ↦ ?_⟩
  have hti : gridNode a N i ∈ Icc 0 a := gridNode_mem_Icc ha.le hN hi
  have hξi : φ (gridNode a N i) ∈ Icc 0 a := hφ (gridNode a N i) hti
  rw [trapSum_eq_compositeTrapezoidal _ a hN, trapSum_eq_compositeTrapezoidal _ a hN]
  exact ⟨hbound hN (gridNode a N i) hti, hbound hN (φ (gridNode a N i)) hξi⟩

end Papers.arxiv_2101_09519
