module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhao Huang, "Improved Fast Iterative
   Algorithm for Eikonal Equation for GPU Computing", arXiv:2106.15869,
   https://arxiv.org/abs/2106.15869. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Eikonal.Continuous
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2106_15869.ImprovedFIM

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Benchmark Speed Models, Gradient-Descent Shortest Paths, and iFIM Witnesses (Examples 1–5)

This module formalizes the mathematical models and discrete/continuous phenomena underlying the
five benchmark examples in Section 4 of Yuhao Huang's *Improved Fast Iterative Algorithm for
Eikonal Equation for GPU Computing* (`arXiv:2106.15869`):

1. **Example 1 — Single-circle expansion ($R = 3, F = 1$)**: exact radial crossing-time map
   `example1CrossingTime`, spherical isocontours $S(c, t + 3)$, and a concrete discrete grid
   execution `example1_discrete_single_pass_exact` showing that Step 2 converges directly with
   $\mathrm{Remedy}_0 = \emptyset$ (Fig. 13).
2. **Example 2 — Two-circle colliding fronts ($X_1 = 3, X_2 = 1.5$ at $(2, -5)$ and $(-2, 5)$)**:
   two-source minimum envelope `example2CrossingTime`, regular-domain Eikonal verification, and
   a concrete colliding-front grid witness `example2_discrete_colliding_fronts_remedy` where
   Step 2 freezes a node prematurely ($\mathrm{Remedy}_0 \neq \emptyset$) and Step 3 repairs it
   to the exact discrete Godunov fixed point (Fig. 14).
3. **Example 3 — Piecewise-constant fast/slow medium (Eq. 7)**: speed field `example3Speed`
   equal to $1$ on $[3, 7]^2$ and $0.01$ elsewhere, global positivity bounds
   $0.01 \le F_3 \le 1$, and interior Eikonal regularity on $(3, 7)^2$.
4. **Example 4 — Obstacle shortest-path model and gradient descent (Eq. 8)**: obstacle speed
   `example4Speed` vanishing on $\mathrm{MAP}_{\mathrm{barrier}}$, discrete barrier isolation
   (`example4_barrier_blocked`), and continuous gradient-descent strict arrival-time decay
   $\frac{d}{dt}(\varphi \circ \gamma)(t) = -1$ (`example4_gradient_descent_strict_decrease`).
5. **Example 5 — Smooth spatially varying speed field (Eq. 9)**: $F_5(x, y) = \sin^2 x +
   \sin^2 y + 0.3$ on $\mathbb{R}^2$, proving $C^\infty$ smoothness, uniform bounds
   $0.3 \le F_5 \le 2.3$, and discrete Godunov local well-posedness.

## Main declarations

- `Papers.arxiv_2106_15869.example1CrossingTime`,
  `Papers.arxiv_2106_15869.example1_isocontour`,
  `Papers.arxiv_2106_15869.example1_eikonal`,
  `Papers.arxiv_2106_15869.example1_discrete_single_pass_exact`.
- `Papers.arxiv_2106_15869.example2Center1`,
  `Papers.arxiv_2106_15869.example2Center2`,
  `Papers.arxiv_2106_15869.example2CrossingTime`,
  `Papers.arxiv_2106_15869.example2_eikonal`,
  `Papers.arxiv_2106_15869.example2_discrete_colliding_fronts_remedy`.
- `Papers.arxiv_2106_15869.example3Speed`,
  `Papers.arxiv_2106_15869.example3Speed_bounds`,
  `Papers.arxiv_2106_15869.example3Speed_pos`,
  `Papers.arxiv_2106_15869.example3_eikonal_fast_block`.
- `Papers.arxiv_2106_15869.example4Speed`,
  `Papers.arxiv_2106_15869.example4_barrier_blocked`,
  `Papers.arxiv_2106_15869.example4_gradient_descent_strict_decrease`.
- `Papers.arxiv_2106_15869.example5Speed`,
  `Papers.arxiv_2106_15869.example5Speed_bounds`,
  `Papers.arxiv_2106_15869.example5Speed_pos`,
  `Papers.arxiv_2106_15869.example5Speed_contDiff`,
  `Papers.arxiv_2106_15869.example5_discrete_wellPosed`.

## Source correspondence

- `paper1.tex` (`arXiv:2106.15869`):
  - Section 4.1, Example 1 & Section 4.2, Fig. 13: `example1CrossingTime`,
    `example1_isocontour`, `example1_eikonal`, `example1_discrete_single_pass_exact`.
  - Section 4.1, Example 2 & Section 4.2, Fig. 14: `example2Center1`, `example2Center2`,
    `example2CrossingTime`, `example2_eikonal`, `example2_discrete_colliding_fronts_remedy`.
  - Section 4.1, Example 3, Eq. (7): `example3Speed`, `example3Speed_bounds`,
    `example3Speed_pos`, `example3_eikonal_fast_block`.
  - Section 4.1, Example 4, Eq. (8): `example4Speed`, `example4_barrier_blocked`,
    `example4_gradient_descent_strict_decrease`.
  - Section 4.1, Example 5, Eq. (9): `example5Speed`, `example5Speed_bounds`,
    `example5Speed_pos`, `example5Speed_contDiff`, `example5_discrete_wellPosed`.

## Formalization Notes

None.
-/

public section

noncomputable section

open PaperLib.NumericalAnalysis Topology

namespace Papers.arxiv_2106_15869

/-! ### 1. Example 1: Single Expanding Circle and Single-Pass iFIM Exactness -/

section Example1

/-- Crossing-time map $\varphi(x) = \|x - c\| - 3$ for a circle of initial radius $R = 3$
expanding at constant speed $F = 1$ (Section 4.1, Example 1). -/
def example1CrossingTime (E : Type*) [NormedAddCommGroup E] (c : E) : E → ℝ :=
  unitRadialCrossingTime c 3

/-- At time $t$, the isocontour $\{\varphi = t\}$ is the sphere $S(c, t + 3)$. -/
theorem example1_isocontour (E : Type*) [NormedAddCommGroup E] (c : E) (t : ℝ) :
    {x : E | example1CrossingTime E c x = t} = Metric.sphere c (t + 3) :=
  isocontour_unitRadialCrossingTime_eq_sphere c 3 t

/-- Away from the center $c$, `example1CrossingTime` solves $\|\nabla \varphi(x)\| = 1$. -/
theorem example1_eikonal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : E) :
    IsStationaryEikonalOn (fun _ ↦ 1) (example1CrossingTime E c) {c}ᶜ :=
  isStationaryEikonalOn_unitRadialCrossingTime c 3

/-- **Single-pass exactness witness (Example 1 / Fig. 13)**: on the 3-node unit-spacing grid
$\Omega = \{0, 1, 2\}$ with single source $S_0 = \{0\}$, $\varphi_0(0) = 0$, and speed $F = 1$,
four iterations of Step 2 (`ifimUpdateRun`) terminate with $\mathrm{Active} = \emptyset$,
exact values $[0, 1, 2]$, and an empty initial $\mathrm{Remedy}$ set (`remedy = ∅`). -/
theorem example1_discrete_single_pass_exact :
    let p0 : GridCoord 1 := ![0]
    let p1 : GridCoord 1 := ![1]
    let p2 : GridCoord 1 := ![2]
    let Ω : Finset (GridCoord 1) := {p0, p1, p2}
    let S₀ : Finset (GridCoord 1) := {p0}
    let Δ : Fin 1 → ℝ := ![1]
    let F : GridCoord 1 → ℝ := fun _ ↦ 1
    let φ₀ : GridCoord 1 → WithTop ℝ := fun _ ↦ (0 : WithTop ℝ)
    let afterStep2 := ifimUpdateRun Ω S₀ Δ F φ₀ 4 (ifimInit Ω S₀ φ₀)
    afterStep2.active = ∅ ∧
      afterStep2.phi p0 = (0 : WithTop ℝ) ∧
      afterStep2.phi p1 = (1 : WithTop ℝ) ∧
      afterStep2.phi p2 = (2 : WithTop ℝ) ∧
      (ifimRemedyInit Ω S₀ Δ F φ₀ afterStep2.phi).remedy = ∅ := by
  intro p0 p1 p2 Ω S₀ Δ F φ₀ afterStep2
  have hΔ : ∀ ν : Fin 1, 0 < Δ ν := fun ν ↦ by fin_cases ν; dsimp [Δ]; norm_num
  have h01 : p1 ∈ axialNeighbors Ω p0 := by
    rw [mem_axialNeighbors_iff]
    refine ⟨by simp [Ω], ⟨0, Or.inr ?_⟩⟩
    ext i; fin_cases i; rfl
  have h10 : p0 ∈ axialNeighbors Ω p1 := mem_axialNeighbors_symm (by simp [Ω]) h01
  have h12 : p2 ∈ axialNeighbors Ω p1 := by
    rw [mem_axialNeighbors_iff]
    refine ⟨by simp [Ω], ⟨0, Or.inr ?_⟩⟩
    ext i; fin_cases i; rfl
  have h21 : p1 ∈ axialNeighbors Ω p2 := mem_axialNeighbors_symm (by simp [Ω]) h12
  have h_nbr0 : axialNeighbors Ω p0 = {p1} := by
    ext x; rw [mem_axialNeighbors_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hxΩ, ⟨⟨_ | _, hν⟩, hdir⟩⟩
      · simp only [Ω, Finset.mem_insert, Finset.mem_singleton] at hxΩ
        rcases hdir with rfl | rfl <;>
          rcases hxΩ with h | h | h <;>
          have h0 := congrFun h 0 <;>
          simp [p0, p1, p2] at h0
        ext i; fin_cases i; rfl
      · omega
    · rintro rfl; exact mem_axialNeighbors_iff.mp h01
  have h_nbr1 : axialNeighbors Ω p1 = {p0, p2} := by
    ext x; rw [mem_axialNeighbors_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, ⟨⟨_ | _, hν⟩, rfl | rfl⟩⟩
      · left; ext i; fin_cases i; rfl
      · right; ext i; fin_cases i; rfl
      · omega
      · omega
    · rintro (rfl | rfl)
      · exact mem_axialNeighbors_iff.mp h10
      · exact mem_axialNeighbors_iff.mp h12
  have h_nbr2 : axialNeighbors Ω p2 = {p1} := by
    ext x; rw [mem_axialNeighbors_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hxΩ, ⟨⟨_ | _, hν⟩, hdir⟩⟩
      · simp only [Ω, Finset.mem_insert, Finset.mem_singleton] at hxΩ
        rcases hdir with rfl | rfl <;>
          rcases hxΩ with h | h | h <;>
          have h0 := congrFun h 0 <;>
          simp [p0, p1, p2] at h0
        ext i; fin_cases i; rfl
      · omega
    · rintro rfl; exact mem_axialNeighbors_iff.mp h21
  have hp01 : p0 ≠ p1 := fun h ↦ by have := congrFun h 0; simp [p0, p1] at this
  have hp02 : p0 ≠ p2 := fun h ↦ by have := congrFun h 0; simp [p0, p2] at this
  have hp12 : p1 ≠ p2 := fun h ↦ by have := congrFun h 0; simp [p1, p2] at this
  have hinit : ifimInit Ω S₀ φ₀ =
      { phi := fun x ↦ if x = p0 then (0 : WithTop ℝ) else ⊤
        source := {p0}
        active := {p1} } := by
    simp [ifimInit_eq, S₀, φ₀, h_nbr0, hp01.symm]
  have hgod_p1_0 :
      gridGodunovOp Ω S₀ Δ F φ₀ (fun x ↦ if x = p0 then (0 : WithTop ℝ) else ⊤) p1 =
        (1 : WithTop ℝ) := by
    rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ _ (by simp [Ω]) (by simp [S₀, hp01.symm]),
      godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def]
    have hm : gridEval Ω (fun x ↦ if x = p0 then (0 : WithTop ℝ) else ⊤) (p1 - Pi.single 0 1) =
        (0 : WithTop ℝ) := by
      have heq : p1 - Pi.single 0 1 = p0 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    have hp : gridEval Ω (fun x ↦ if x = p0 then (0 : WithTop ℝ) else ⊤) (p1 + Pi.single 0 1) =
        ⊤ := by
      have heq : p1 + Pi.single 0 1 = p2 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp02.symm)]
    rw [hm, hp, min_top_right]
    dsimp [Δ, F]; simp
  have hgod_p1_1 :
      gridGodunovOp Ω S₀ Δ F φ₀
        (fun x ↦ if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤) p1 =
        (1 : WithTop ℝ) := by
    rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ _ (by simp [Ω]) (by simp [S₀, hp01.symm]),
      godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def]
    have hm : gridEval Ω
        (fun x ↦ if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤)
        (p1 - Pi.single 0 1) = (0 : WithTop ℝ) := by
      have heq : p1 - Pi.single 0 1 = p0 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp01),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    have hp : gridEval Ω
        (fun x ↦ if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤)
        (p1 + Pi.single 0 1) = ⊤ := by
      have heq : p1 + Pi.single 0 1 = p2 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp12.symm),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp02.symm)]
    rw [hm, hp, min_top_right]
    dsimp [Δ, F]; simp
  have hgod_p2_1 :
      gridGodunovOp Ω S₀ Δ F φ₀
        (fun x ↦ if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤) p2 =
        (2 : WithTop ℝ) := by
    rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ _ (by simp [Ω]) (by simp [S₀, hp02.symm]),
      godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def]
    have hm : gridEval Ω
        (fun x ↦ if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤)
        (p2 - Pi.single 0 1) = (1 : WithTop ℝ) := by
      have heq : p2 - Pi.single 0 1 = p1 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    have hp : gridEval Ω
        (fun x ↦ if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤)
        (p2 + Pi.single 0 1) = ⊤ := by
      have hnot : p2 + Pi.single 0 1 ∉ Ω := by
        simp only [Ω, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;> have h0 := congrFun h 0 <;> simp [p0, p1, p2] at h0
      rw [gridEval_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)]
    rw [hm, hp, min_top_right]
    dsimp [Δ, F]; norm_num
  have hgod_p1_2 :
      gridGodunovOp Ω S₀ Δ F φ₀
        (fun x ↦ if x = p2 then (2 : WithTop ℝ) else
          if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤) p1 =
        (1 : WithTop ℝ) := by
    rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ _ (by simp [Ω]) (by simp [S₀, hp01.symm]),
      godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def]
    have hm : gridEval Ω
        (fun x ↦ if x = p2 then (2 : WithTop ℝ) else
          if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤)
        (p1 - Pi.single 0 1) = (0 : WithTop ℝ) := by
      have heq : p1 - Pi.single 0 1 = p0 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp02),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp01),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    have hp : gridEval Ω
        (fun x ↦ if x = p2 then (2 : WithTop ℝ) else
          if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤)
        (p1 + Pi.single 0 1) = (2 : WithTop ℝ) := by
      have heq : p1 + Pi.single 0 1 = p2 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    rw [hm, hp, min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))]
    dsimp [Δ, F]; norm_num
  have hgod_p2_2 :
      gridGodunovOp Ω S₀ Δ F φ₀
        (fun x ↦ if x = p2 then (2 : WithTop ℝ) else
          if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤) p2 =
        (2 : WithTop ℝ) := by
    rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ _ (by simp [Ω]) (by simp [S₀, hp02.symm]),
      godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def]
    have hm : gridEval Ω
        (fun x ↦ if x = p2 then (2 : WithTop ℝ) else
          if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤)
        (p2 - Pi.single 0 1) = (1 : WithTop ℝ) := by
      have heq : p2 - Pi.single 0 1 = p1 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp12),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    have hp : gridEval Ω
        (fun x ↦ if x = p2 then (2 : WithTop ℝ) else
          if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤)
        (p2 + Pi.single 0 1) = ⊤ := by
      have hnot : p2 + Pi.single 0 1 ∉ Ω := by
        simp only [Ω, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;> have h0 := congrFun h 0 <;> simp [p0, p1, p2] at h0
      rw [gridEval_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)]
    rw [hm, hp, min_top_right]
    dsimp [Δ, F]; norm_num
  have hstep1 : ifimUpdateStep Ω S₀ Δ F φ₀ (ifimInit Ω S₀ φ₀) =
      { phi := fun x ↦ if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤
        source := {p0}
        active := {p1} } := by
    rw [hinit, ifimUpdateStep_eq]
    dsimp only
    have hconv : ({p1} : Finset (GridCoord 1)).filter
        (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ (fun y ↦ if y = p0 then (0 : WithTop ℝ) else ⊤) x =
          if x = p0 then (0 : WithTop ℝ) else ⊤) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl heq
      rw [hgod_p1_0, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp01.symm)] at heq
      norm_num at heq
    rw [hconv]
    refine IfimIterate.ext (funext fun x ↦ ?_) (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_)
    · dsimp only
      by_cases hx1 : x = p1
      · subst hx1
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_singleton_self _) hn),
          hgod_p1_0, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (Finset.mem_singleton.mp hp) hx1),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hx1)]
    · simp only [Finset.union_empty]
    · simp only [Finset.sdiff_empty, Finset.biUnion_empty, Finset.empty_sdiff, Finset.union_empty]
  have hstep2 : ifimUpdateStep Ω S₀ Δ F φ₀ (ifimUpdateStep Ω S₀ Δ F φ₀ (ifimInit Ω S₀ φ₀)) =
      { phi := fun x ↦ if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤
        source := {p0, p1}
        active := {p2} } := by
    rw [hstep1, ifimUpdateStep_eq]
    dsimp only
    have hconv : ({p1} : Finset (GridCoord 1)).filter
        (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀
          (fun y ↦ if y = p1 then (1 : WithTop ℝ) else if y = p0 then (0 : WithTop ℝ) else ⊤) x =
          if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤) = {p1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      rw [hgod_p1_1, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    rw [hconv]
    refine IfimIterate.ext (funext fun x ↦ ?_) (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_)
    · dsimp only
      by_cases hx1 : x = p1
      · subst hx1
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_singleton_self _) hn),
          hgod_p1_1, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (Finset.mem_singleton.mp hp) hx1)]
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    · simp only [Finset.sdiff_self, Finset.empty_union, Finset.singleton_biUnion, h_nbr1,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · exact absurd (Or.inr rfl) hnot
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, by simp [hp12.symm, hp02.symm]⟩
  have hstep3 :
      ifimUpdateRun Ω S₀ Δ F φ₀ 3 (ifimInit Ω S₀ φ₀) =
        { phi := fun x ↦ if x = p2 then (2 : WithTop ℝ) else
            if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤
          source := {p0, p1}
          active := {p2} } := by
    rw [ifimUpdateRun_succ, ifimUpdateRun_succ, ifimUpdateRun_succ, ifimUpdateRun_zero,
      hstep2, ifimUpdateStep_eq]
    dsimp only
    have hconv : ({p2} : Finset (GridCoord 1)).filter
        (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀
          (fun y ↦ if y = p1 then (1 : WithTop ℝ) else if y = p0 then (0 : WithTop ℝ) else ⊤) x =
          if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl heq
      rw [hgod_p2_1,
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp12.symm),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp02.symm)] at heq
      exact WithTop.coe_ne_top heq
    rw [hconv]
    refine IfimIterate.ext (funext fun x ↦ ?_) (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_)
    · dsimp only
      by_cases hx2 : x = p2
      · subst hx2
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_singleton_self _) hn),
          hgod_p2_1, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (Finset.mem_singleton.mp hp) hx2),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hx2)]
    · simp only [Finset.union_empty]
    · simp only [Finset.sdiff_empty, Finset.biUnion_empty, Finset.empty_sdiff, Finset.union_empty]
  have hstep4 :
      afterStep2 =
        { phi := fun x ↦ if x = p2 then (2 : WithTop ℝ) else
            if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤
          source := {p0, p1, p2}
          active := ∅ } := by
    change ifimUpdateRun Ω S₀ Δ F φ₀ 4 (ifimInit Ω S₀ φ₀) = _
    rw [ifimUpdateRun_succ_right, hstep3, ifimUpdateStep_eq]
    dsimp only
    have hconv : ({p2} : Finset (GridCoord 1)).filter
        (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀
          (fun y ↦ if y = p2 then (2 : WithTop ℝ) else
            if y = p1 then (1 : WithTop ℝ) else if y = p0 then (0 : WithTop ℝ) else ⊤) x =
          if x = p2 then (2 : WithTop ℝ) else
            if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤) = {p2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      rw [hgod_p2_2, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    rw [hconv]
    refine IfimIterate.ext (funext fun x ↦ ?_) (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_)
    · dsimp only
      by_cases hx2 : x = p2
      · subst hx2
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_singleton_self _) hn),
          hgod_p2_2, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (Finset.mem_singleton.mp hp) hx2)]
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · simp only [Finset.sdiff_self, Finset.empty_union, Finset.singleton_biUnion, h_nbr2,
        Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union, Finset.mem_insert,
        Finset.notMem_empty, iff_false, not_and]
      rintro rfl hnot
      exact hnot (by simp)
  rw [hstep4]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp02),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp01),
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
  · dsimp only
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp12),
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
  · dsimp only
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
  · rw [ifimRemedyInit_eq]
    dsimp only
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
    rintro hx hne
    simp only [Ω, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · have hgod0 :
          gridGodunovOp Ω S₀ Δ F φ₀
            (fun x ↦ if x = p2 then (2 : WithTop ℝ) else
              if x = p1 then (1 : WithTop ℝ) else if x = p0 then (0 : WithTop ℝ) else ⊤) p0 =
            (0 : WithTop ℝ) := by
        rw [gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ _ (by simp [S₀])]
      have hrhs : (if p0 = p2 then (2 : WithTop ℝ) else
          if p0 = p1 then (1 : WithTop ℝ) else if p0 = p0 then (0 : WithTop ℝ) else ⊤) =
          (0 : WithTop ℝ) := by
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp02),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp01),
          ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      exact hne (hgod0.trans hrhs.symm)
    · have hrhs : (if p1 = p2 then (2 : WithTop ℝ) else
          if p1 = p1 then (1 : WithTop ℝ) else if p1 = p0 then (0 : WithTop ℝ) else ⊤) =
          (1 : WithTop ℝ) := by
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp12),
          ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      exact hne (hgod_p1_2.trans hrhs.symm)
    · have hrhs : (if p2 = p2 then (2 : WithTop ℝ) else
          if p2 = p1 then (1 : WithTop ℝ) else if p2 = p0 then (0 : WithTop ℝ) else ⊤) =
          (2 : WithTop ℝ) :=
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)
      exact hne (hgod_p2_2.trans hrhs.symm)

end Example1

/-! ### 2. Example 2: Two Expanding Circles and Colliding-Front Remedy -/

section Example2

/-- First circle center $c_1 = (2, -5) \in \mathbb{R}^2$ in Example 2 (Section 4.1). -/
def example2Center1 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, -5]

/-- Second circle center $c_2 = (-2, 5) \in \mathbb{R}^2$ in Example 2 (Section 4.1). -/
def example2Center2 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-2, 5]

/-- Two-circle crossing-time envelope $\varphi(x) = \min(\|x - c_1\| - 3, \|x - c_2\| - 1.5)$
for Example 2 with $F = 1$ (Section 4.1). -/
def example2CrossingTime : EuclideanSpace ℝ (Fin 2) → ℝ :=
  twoSourceCrossingTime
    (unitRadialCrossingTime example2Center1 3)
    (unitRadialCrossingTime example2Center2 (3 / 2))

/-- Away from the two centers and their equidistant locus, `example2CrossingTime` solves
$\|\nabla \varphi(x)\| = 1$. -/
theorem example2_eikonal :
    IsStationaryEikonalOn (fun _ ↦ 1) example2CrossingTime
      {x ∈ ({example2Center1}ᶜ ∩ {example2Center2}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) |
        unitRadialCrossingTime example2Center1 3 x ≠
          unitRadialCrossingTime example2Center2 (3 / 2) x} :=
  isStationaryEikonalOn_twoSource_unitRadialCrossingTime example2Center1 example2Center2 3 (3 / 2)

/-- **Colliding-front error and Remedy correction witness (Example 2 / Fig. 14)**:
on the 5-node unit-spacing grid $\Omega = \{0, 1, 2, 3, 4\}$ with asymmetric sources
$S_0 = \{0, 4\}$, $\varphi_0(0) = 0$, $\varphi_0(4) = 5$, and $F = 1$, four iterations of Step 2
(`ifimUpdateRun`) terminate with $\mathrm{Active} = \emptyset$ and a prematurely frozen value
$\varphi(3) = 6$, so Step 3 places node $3$ into $\mathrm{Remedy}_0 \neq \emptyset$ and repairs
it to the exact discrete Godunov fixed point $[0, 1, 2, 3, 5]$. -/
theorem example2_discrete_colliding_fronts_remedy :
    let p0 : GridCoord 1 := ![0]
    let p1 : GridCoord 1 := ![1]
    let p2 : GridCoord 1 := ![2]
    let p3 : GridCoord 1 := ![3]
    let p4 : GridCoord 1 := ![4]
    let Ω : Finset (GridCoord 1) := {p0, p1, p2, p3, p4}
    let S₀ : Finset (GridCoord 1) := {p0, p4}
    let Δ : Fin 1 → ℝ := ![1]
    let F : GridCoord 1 → ℝ := fun _ ↦ 1
    let φ₀ : GridCoord 1 → WithTop ℝ := fun x ↦ if x = p0 then (0 : WithTop ℝ) else (5 : WithTop ℝ)
    let afterStep2 := ifimUpdateRun Ω S₀ Δ F φ₀ 4 (ifimInit Ω S₀ φ₀)
    let rem0 := ifimRemedyInit Ω S₀ Δ F φ₀ afterStep2.phi
    let afterStep3 := ifimRemedyRun Ω S₀ Δ F φ₀ (Ω.card + 1) rem0
    afterStep2.active = ∅ ∧
      afterStep2.phi p3 = (6 : WithTop ℝ) ∧
      p3 ∈ rem0.remedy ∧
      afterStep3.remedy = ∅ ∧
      afterStep3.phi p0 = (0 : WithTop ℝ) ∧
      afterStep3.phi p1 = (1 : WithTop ℝ) ∧
      afterStep3.phi p2 = (2 : WithTop ℝ) ∧
      afterStep3.phi p3 = (3 : WithTop ℝ) ∧
      afterStep3.phi p4 = (5 : WithTop ℝ) := by
  intro p0 p1 p2 p3 p4 Ω S₀ Δ F φ₀ afterStep2 rem0 afterStep3
  have hS : S₀ ⊆ Ω := by intro x hx; simp [S₀, Ω] at hx ⊢; tauto
  have hΔ : ∀ ν : Fin 1, 0 < Δ ν := fun ν ↦ by fin_cases ν; dsimp [Δ]; norm_num
  have hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x := fun _ _ _ ↦ by dsimp [F]; norm_num
  have hp01 : p0 ≠ p1 := fun h ↦ by have := congrFun h 0; simp [p0, p1] at this
  have hp02 : p0 ≠ p2 := fun h ↦ by have := congrFun h 0; simp [p0, p2] at this
  have hp03 : p0 ≠ p3 := fun h ↦ by have := congrFun h 0; simp [p0, p3] at this
  have hp04 : p0 ≠ p4 := fun h ↦ by have := congrFun h 0; simp [p0, p4] at this
  have hp12 : p1 ≠ p2 := fun h ↦ by have := congrFun h 0; simp [p1, p2] at this
  have hp13 : p1 ≠ p3 := fun h ↦ by have := congrFun h 0; simp [p1, p3] at this
  have hp14 : p1 ≠ p4 := fun h ↦ by have := congrFun h 0; simp [p1, p4] at this
  have hp23 : p2 ≠ p3 := fun h ↦ by have := congrFun h 0; simp [p2, p3] at this
  have hp24 : p2 ≠ p4 := fun h ↦ by have := congrFun h 0; simp [p2, p4] at this
  have hp34 : p3 ≠ p4 := fun h ↦ by have := congrFun h 0; simp [p3, p4] at this
  have h_nbr0 : axialNeighbors Ω p0 = {p1} := by
    ext x; rw [mem_axialNeighbors_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hxΩ, ⟨⟨_ | _, hν⟩, hdir⟩⟩
      · simp only [Ω, Finset.mem_insert, Finset.mem_singleton] at hxΩ
        rcases hdir with rfl | rfl <;>
          rcases hxΩ with h | h | h | h | h <;>
          have h0 := congrFun h 0 <;>
          simp [p0, p1, p2, p3, p4] at h0
        ext i; fin_cases i; rfl
      · omega
    · rintro rfl; refine ⟨by simp [Ω], ⟨0, Or.inr ?_⟩⟩; ext i; fin_cases i; rfl
  have h_nbr4 : axialNeighbors Ω p4 = {p3} := by
    ext x; rw [mem_axialNeighbors_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hxΩ, ⟨⟨_ | _, hν⟩, hdir⟩⟩
      · simp only [Ω, Finset.mem_insert, Finset.mem_singleton] at hxΩ
        rcases hdir with rfl | rfl <;>
          rcases hxΩ with h | h | h | h | h <;>
          have h0 := congrFun h 0 <;>
          simp [p0, p1, p2, p3, p4] at h0
        ext i; fin_cases i; rfl
      · omega
    · rintro rfl; refine ⟨by simp [Ω], ⟨0, Or.inl ?_⟩⟩; ext i; fin_cases i; rfl
  have h_nbr1 : axialNeighbors Ω p1 = {p0, p2} := by
    ext x; rw [mem_axialNeighbors_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, ⟨⟨_ | _, hν⟩, rfl | rfl⟩⟩
      · left; ext i; fin_cases i; rfl
      · right; ext i; fin_cases i; rfl
      · omega
      · omega
    · rintro (rfl | rfl)
      · refine ⟨by simp [Ω], ⟨0, Or.inl ?_⟩⟩; ext i; fin_cases i; rfl
      · refine ⟨by simp [Ω], ⟨0, Or.inr ?_⟩⟩; ext i; fin_cases i; rfl
  have h_nbr2 : axialNeighbors Ω p2 = {p1, p3} := by
    ext x; rw [mem_axialNeighbors_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, ⟨⟨_ | _, hν⟩, rfl | rfl⟩⟩
      · left; ext i; fin_cases i; rfl
      · right; ext i; fin_cases i; rfl
      · omega
      · omega
    · rintro (rfl | rfl)
      · refine ⟨by simp [Ω], ⟨0, Or.inl ?_⟩⟩; ext i; fin_cases i; rfl
      · refine ⟨by simp [Ω], ⟨0, Or.inr ?_⟩⟩; ext i; fin_cases i; rfl
  have h_nbr3 : axialNeighbors Ω p3 = {p2, p4} := by
    ext x; rw [mem_axialNeighbors_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, ⟨⟨_ | _, hν⟩, rfl | rfl⟩⟩
      · left; ext i; fin_cases i; rfl
      · right; ext i; fin_cases i; rfl
      · omega
      · omega
    · rintro (rfl | rfl)
      · refine ⟨by simp [Ω], ⟨0, Or.inl ?_⟩⟩; ext i; fin_cases i; rfl
      · refine ⟨by simp [Ω], ⟨0, Or.inr ?_⟩⟩; ext i; fin_cases i; rfl
  let ψ₀ : GridCoord 1 → WithTop ℝ :=
    fun x ↦ if x = p0 then (0 : WithTop ℝ) else if x = p4 then (5 : WithTop ℝ) else ⊤
  let ψ₁ : GridCoord 1 → WithTop ℝ :=
    fun x ↦ if x = p1 then (1 : WithTop ℝ) else if x = p3 then (6 : WithTop ℝ) else ψ₀ x
  let ψ₂ : GridCoord 1 → WithTop ℝ :=
    fun x ↦ if x = p2 then (2 : WithTop ℝ) else ψ₁ x
  have hinit : ifimInit Ω S₀ φ₀ = { phi := ψ₀, source := {p0, p4}, active := {p1, p3} } := by
    rw [ifimInit_eq]
    have hphi : (fun x ↦ if x ∈ S₀ then φ₀ x else ⊤) = ψ₀ := by
      ext x
      dsimp [S₀, φ₀, ψ₀]
      by_cases hx0 : x = p0
      · subst hx0; simp
      · by_cases hx4 : x = p4
        · subst hx4; simp [hx0]
        · simp [hx0, hx4]
    rw [hphi]
    refine IfimIterate.ext rfl rfl (Finset.ext fun x ↦ ?_)
    simp only [S₀, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨y, rfl | rfl, hy⟩, -⟩
      · rw [h_nbr0, Finset.mem_singleton] at hy; exact Or.inl hy
      · rw [h_nbr4, Finset.mem_singleton] at hy; exact Or.inr hy
    · rintro (rfl | rfl)
      · refine ⟨⟨p0, Or.inl rfl, ?_⟩, by simp [hp01.symm, hp14]⟩
        rw [h_nbr0]; exact Finset.mem_singleton_self _
      · refine ⟨⟨p4, Or.inr rfl, ?_⟩, by simp [hp03.symm, hp34]⟩
        rw [h_nbr4]; exact Finset.mem_singleton_self _
  have hgod_ψ₀_p1 : gridGodunovOp Ω S₀ Δ F φ₀ ψ₀ p1 = (1 : WithTop ℝ) := by
    rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ ψ₀ (by simp [Ω]) (by simp [S₀, hp01.symm, hp14]),
      godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def]
    have hm : gridEval Ω ψ₀ (p1 - Pi.single 0 1) = (0 : WithTop ℝ) := by
      have heq : p1 - Pi.single 0 1 = p0 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn)]; simp [ψ₀]
    have hp : gridEval Ω ψ₀ (p1 + Pi.single 0 1) = ⊤ := by
      have heq : p1 + Pi.single 0 1 = p2 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn)]
      simp [ψ₀, hp02.symm, hp24]
    rw [hm, hp, min_top_right]; dsimp [Δ, F]; norm_num
  have hgod_ψ₀_p3 : gridGodunovOp Ω S₀ Δ F φ₀ ψ₀ p3 = (6 : WithTop ℝ) := by
    rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ ψ₀ (by simp [Ω]) (by simp [S₀, hp03.symm, hp34]),
      godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def]
    have hm : gridEval Ω ψ₀ (p3 - Pi.single 0 1) = ⊤ := by
      have heq : p3 - Pi.single 0 1 = p2 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn)]
      simp [ψ₀, hp02.symm, hp24]
    have hp : gridEval Ω ψ₀ (p3 + Pi.single 0 1) = (5 : WithTop ℝ) := by
      have heq : p3 + Pi.single 0 1 = p4 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn)]
      simp [ψ₀, hp04.symm]
    rw [hm, hp, min_top_left]; dsimp [Δ, F]; norm_num
  have hgod_ψ₁_p1 : gridGodunovOp Ω S₀ Δ F φ₀ ψ₁ p1 = (1 : WithTop ℝ) := by
    rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ ψ₁ (by simp [Ω]) (by simp [S₀, hp01.symm, hp14]),
      godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def]
    have hm : gridEval Ω ψ₁ (p1 - Pi.single 0 1) = (0 : WithTop ℝ) := by
      have heq : p1 - Pi.single 0 1 = p0 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn)]
      simp [ψ₁, ψ₀, hp01, hp03]
    have hp : gridEval Ω ψ₁ (p1 + Pi.single 0 1) = ⊤ := by
      have heq : p1 + Pi.single 0 1 = p2 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn)]
      simp [ψ₁, ψ₀, hp12.symm, hp23, hp02.symm, hp24]
    rw [hm, hp, min_top_right]; dsimp [Δ, F]; norm_num
  have hgod_ψ₁_p3 : gridGodunovOp Ω S₀ Δ F φ₀ ψ₁ p3 = (6 : WithTop ℝ) := by
    rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ ψ₁ (by simp [Ω]) (by simp [S₀, hp03.symm, hp34]),
      godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def]
    have hm : gridEval Ω ψ₁ (p3 - Pi.single 0 1) = ⊤ := by
      have heq : p3 - Pi.single 0 1 = p2 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn)]
      simp [ψ₁, ψ₀, hp12.symm, hp23, hp02.symm, hp24]
    have hp : gridEval Ω ψ₁ (p3 + Pi.single 0 1) = (5 : WithTop ℝ) := by
      have heq : p3 + Pi.single 0 1 = p4 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn)]
      simp [ψ₁, ψ₀, hp14.symm, hp34.symm, hp04.symm]
    rw [hm, hp, min_top_left]; dsimp [Δ, F]; norm_num
  have hgod_ψ₁_p2 : gridGodunovOp Ω S₀ Δ F φ₀ ψ₁ p2 = (2 : WithTop ℝ) := by
    rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ ψ₁ (by simp [Ω]) (by simp [S₀, hp02.symm, hp24]),
      godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def]
    have hm : gridEval Ω ψ₁ (p2 - Pi.single 0 1) = (1 : WithTop ℝ) := by
      have heq : p2 - Pi.single 0 1 = p1 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn)]
      simp [ψ₁]
    have hp : gridEval Ω ψ₁ (p2 + Pi.single 0 1) = (6 : WithTop ℝ) := by
      have heq : p2 + Pi.single 0 1 = p3 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn)]
      simp [ψ₁, hp13.symm]
    rw [hm, hp, min_eq_left (by norm_num)]; dsimp [Δ, F]; norm_num
  have hgod_ψ₂_p2 : gridGodunovOp Ω S₀ Δ F φ₀ ψ₂ p2 = (2 : WithTop ℝ) := by
    rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ ψ₂ (by simp [Ω]) (by simp [S₀, hp02.symm, hp24]),
      godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def]
    have hm : gridEval Ω ψ₂ (p2 - Pi.single 0 1) = (1 : WithTop ℝ) := by
      have heq : p2 - Pi.single 0 1 = p1 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn)]
      simp [ψ₂, ψ₁, hp12]
    have hp : gridEval Ω ψ₂ (p2 + Pi.single 0 1) = (6 : WithTop ℝ) := by
      have heq : p2 + Pi.single 0 1 = p3 := by ext i; fin_cases i; rfl
      rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn)]
      simp [ψ₂, ψ₁, hp23.symm, hp13.symm]
    rw [hm, hp, min_eq_left (by norm_num)]; dsimp [Δ, F]; norm_num
  have hstep1 : ifimUpdateStep Ω S₀ Δ F φ₀ (ifimInit Ω S₀ φ₀) =
      { phi := ψ₁, source := {p0, p4}, active := {p1, p3} } := by
    rw [hinit, ifimUpdateStep_eq]; dsimp only
    have hconv : ({p1, p3} : Finset (GridCoord 1)).filter
        (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ ψ₀ x = ψ₀ x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) heq
      · rw [hgod_ψ₀_p1] at heq; simp [ψ₀, hp01.symm, hp14] at heq
      · rw [hgod_ψ₀_p3] at heq; simp [ψ₀, hp03.symm, hp34] at heq
    rw [hconv]
    refine IfimIterate.ext (funext fun x ↦ ?_) (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_)
    · dsimp only
      by_cases hx1 : x = p1
      · subst hx1
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp) hn), hgod_ψ₀_p1]
        simp [ψ₁]
      · by_cases hx3 : x = p3
        · subst hx3
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp) hn), hgod_ψ₀_p3]
          simp [ψ₁, hp13.symm]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ by simp [hx1, hx3] at hp)]
          simp [ψ₁, hx1, hx3]
    · simp only [Finset.union_empty]
    · simp only [Finset.sdiff_empty, Finset.biUnion_empty, Finset.empty_sdiff, Finset.union_empty]
  have hstep2 :
      ifimUpdateRun Ω S₀ Δ F φ₀ 2 (ifimInit Ω S₀ φ₀) =
        { phi := ψ₁, source := {p0, p1, p3, p4}, active := {p2} } := by
    rw [ifimUpdateRun_succ_right, ifimUpdateRun_succ_right, ifimUpdateRun_zero,
      hstep1, ifimUpdateStep_eq]
    dsimp only
    have hconv : ({p1, p3} : Finset (GridCoord 1)).filter
        (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ ψ₁ x = ψ₁ x) = {p1, p3} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl)
      · exact hgod_ψ₁_p1.trans (by simp [ψ₁])
      · exact hgod_ψ₁_p3.trans (by simp [ψ₁, hp13.symm])
    rw [hconv]
    refine IfimIterate.ext (funext fun x ↦ ?_) (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_)
    · dsimp only
      by_cases hx1 : x = p1
      · subst hx1
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp) hn), hgod_ψ₁_p1]
        simp [ψ₁]
      · by_cases hx3 : x = p3
        · subst hx3
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp) hn), hgod_ψ₁_p3]
          simp [ψ₁, hp13.symm]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ by simp [hx1, hx3] at hp)]
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · simp only [Finset.sdiff_self, Finset.empty_union, Finset.mem_sdiff, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      constructor
      · rintro ⟨⟨y, rfl | rfl, hy⟩, hnot⟩
        · rw [h_nbr1, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact absurd (Or.inr (Or.inl rfl)) hnot
          · rfl
        · rw [h_nbr3, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · rfl
          · exact absurd (Or.inr (Or.inr rfl)) hnot
      · rintro rfl
        refine ⟨⟨p1, Or.inl rfl, ?_⟩, ?_⟩
        · rw [h_nbr1]; simp
        · simp [hp12.symm, hp23, hp02.symm, hp24]
  have hstep3 :
      ifimUpdateRun Ω S₀ Δ F φ₀ 3 (ifimInit Ω S₀ φ₀) =
        { phi := ψ₂, source := {p0, p1, p3, p4}, active := {p2} } := by
    rw [ifimUpdateRun_succ_right, hstep2, ifimUpdateStep_eq]
    dsimp only
    have hconv : ({p2} : Finset (GridCoord 1)).filter
        (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ ψ₁ x = ψ₁ x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl heq
      rw [hgod_ψ₁_p2] at heq
      simp [ψ₁, ψ₀, hp12.symm, hp23, hp02.symm, hp24] at heq
    rw [hconv]
    refine IfimIterate.ext (funext fun x ↦ ?_) (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_)
    · dsimp only
      by_cases hx2 : x = p2
      · subst hx2
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_singleton_self _) hn), hgod_ψ₁_p2]
        simp [ψ₂]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (Finset.mem_singleton.mp hp) hx2)]
        simp [ψ₂, hx2]
    · simp only [Finset.union_empty]
    · simp only [Finset.sdiff_empty, Finset.biUnion_empty, Finset.empty_sdiff, Finset.union_empty]
  have hstep4 :
      afterStep2 =
        { phi := ψ₂, source := {p0, p1, p2, p3, p4}, active := ∅ } := by
    change ifimUpdateRun Ω S₀ Δ F φ₀ 4 (ifimInit Ω S₀ φ₀) = _
    rw [ifimUpdateRun_succ_right, hstep3, ifimUpdateStep_eq]
    dsimp only
    have hconv : ({p2} : Finset (GridCoord 1)).filter
        (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ ψ₂ x = ψ₂ x) = {p2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      exact hgod_ψ₂_p2.trans (by simp [ψ₂])
    rw [hconv]
    refine IfimIterate.ext (funext fun x ↦ ?_) (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_)
    · dsimp only
      by_cases hx2 : x = p2
      · subst hx2
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_singleton_self _) hn), hgod_ψ₂_p2]
        simp [ψ₂]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (Finset.mem_singleton.mp hp) hx2)]
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · simp only [Finset.sdiff_self, Finset.empty_union, Finset.singleton_biUnion, h_nbr2,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) hnot
      · exact hnot (by simp)
      · exact hnot (by simp)
  have hphi3 : afterStep2.phi p3 = (6 : WithTop ℝ) := by
    rw [hstep4]; simp [ψ₂, ψ₁, hp23.symm, hp13.symm]
  have hp3_rem : p3 ∈ rem0.remedy := by
    change p3 ∈ (ifimRemedyInit Ω S₀ Δ F φ₀ afterStep2.phi).remedy
    rw [ifimRemedyInit_eq, Finset.mem_filter, Finset.mem_sdiff, hphi3]
    refine ⟨⟨by simp [Ω], by simp [S₀, hp03.symm, hp34]⟩, ?_⟩
    have hgod3 : gridGodunovOp Ω S₀ Δ F φ₀ afterStep2.phi p3 = (3 : WithTop ℝ) := by
      rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ _ (by simp [Ω]) (by simp [S₀, hp03.symm, hp34]),
        godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def]
      have hm : gridEval Ω afterStep2.phi (p3 - Pi.single 0 1) = (2 : WithTop ℝ) := by
        have heq : p3 - Pi.single 0 1 = p2 := by ext i; fin_cases i; rfl
        rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn), hstep4]
        simp [ψ₂]
      have hp : gridEval Ω afterStep2.phi (p3 + Pi.single 0 1) = (5 : WithTop ℝ) := by
        have heq : p3 + Pi.single 0 1 = p4 := by ext i; fin_cases i; rfl
        rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn), hstep4]
        simp [ψ₂, ψ₁, ψ₀, hp24.symm, hp14.symm, hp34.symm, hp04.symm]
      rw [hm, hp, min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))]; dsimp [Δ, F]; norm_num
    rw [hgod3]
    norm_num
  let φ_star : GridCoord 1 → WithTop ℝ :=
    fun x ↦ if x = p0 then (0 : WithTop ℝ) else if x = p1 then (1 : WithTop ℝ) else
      if x = p2 then (2 : WithTop ℝ) else if x = p3 then (3 : WithTop ℝ) else (5 : WithTop ℝ)
  have hφ_star_0 : φ_star p0 = (0 : WithTop ℝ) := by
    dsimp only [φ_star]; exact ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)
  have hφ_star_1 : φ_star p1 = (1 : WithTop ℝ) := by
    dsimp only [φ_star]
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp01.symm),
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
  have hφ_star_2 : φ_star p2 = (2 : WithTop ℝ) := by
    dsimp only [φ_star]
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp02.symm),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp12.symm),
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
  have hφ_star_3 : φ_star p3 = (3 : WithTop ℝ) := by
    dsimp only [φ_star]
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp03.symm),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp13.symm),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp23.symm),
      ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
  have hφ_star_4 : φ_star p4 = (5 : WithTop ℝ) := by
    dsimp only [φ_star]
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp04.symm),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp14.symm),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp24.symm),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp34.symm)]
  have hstar : IsGridGodunovFixedPoint Ω S₀ Δ F φ₀ φ_star := by
    intro x hxΩ
    simp only [Ω, Finset.mem_insert, Finset.mem_singleton] at hxΩ
    rcases hxΩ with rfl | rfl | rfl | rfl | rfl
    · rw [gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ φ_star (by simp [S₀]), hφ_star_0]
      dsimp only [φ₀]; exact ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)
    · rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ φ_star (by simp [Ω])
          (by simp [S₀, hp01.symm, hp14]),
        godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def, hφ_star_1]
      have hm : gridEval Ω φ_star (p1 - Pi.single 0 1) = (0 : WithTop ℝ) := by
        have heq : p1 - Pi.single 0 1 = p0 := by ext i; fin_cases i; rfl
        rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn), hφ_star_0]
      have hp : gridEval Ω φ_star (p1 + Pi.single 0 1) = (2 : WithTop ℝ) := by
        have heq : p1 + Pi.single 0 1 = p2 := by ext i; fin_cases i; rfl
        rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn), hφ_star_2]
      rw [hm, hp, min_eq_left (by norm_num)]; dsimp [Δ, F]; norm_num
    · rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ φ_star (by simp [Ω])
          (by simp [S₀, hp02.symm, hp24]),
        godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def, hφ_star_2]
      have hm : gridEval Ω φ_star (p2 - Pi.single 0 1) = (1 : WithTop ℝ) := by
        have heq : p2 - Pi.single 0 1 = p1 := by ext i; fin_cases i; rfl
        rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn), hφ_star_1]
      have hp : gridEval Ω φ_star (p2 + Pi.single 0 1) = (3 : WithTop ℝ) := by
        have heq : p2 + Pi.single 0 1 = p3 := by ext i; fin_cases i; rfl
        rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn), hφ_star_3]
      rw [hm, hp, min_eq_left (by norm_num)]; dsimp [Δ, F]; norm_num
    · rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ φ_star (by simp [Ω])
          (by simp [S₀, hp03.symm, hp34]),
        godunovLocal_fin1 hΔ (by dsimp [F]; norm_num), axialNeighborMin_def, hφ_star_3]
      have hm : gridEval Ω φ_star (p3 - Pi.single 0 1) = (2 : WithTop ℝ) := by
        have heq : p3 - Pi.single 0 1 = p2 := by ext i; fin_cases i; rfl
        rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn), hφ_star_2]
      have hp : gridEval Ω φ_star (p3 + Pi.single 0 1) = (5 : WithTop ℝ) := by
        have heq : p3 + Pi.single 0 1 = p4 := by ext i; fin_cases i; rfl
        rw [heq, gridEval_def, ite_eq_left_iff.mpr (fun hn ↦ absurd (by simp [Ω]) hn), hφ_star_4]
      rw [hm, hp, min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))]; dsimp [Δ, F]; norm_num
    · rw [gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ φ_star (by simp [S₀]), hφ_star_4]
      dsimp only [φ₀]; exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp04.symm)
  have hsup2 : IsGridGodunovSupersolution Ω S₀ Δ F φ₀ afterStep2.phi :=
    ifimUpdateRun_supersolution hΔ hF 4 (ifimInit_supersolution Δ F φ₀)
  have hfix3 : IsGridGodunovFixedPoint Ω S₀ Δ F φ₀ afterStep3.phi :=
    ifimRemedyRun_isFixedPoint hΔ hF hsup2
  have heq_star := eq_of_isGridGodunovFixedPoint hS hΔ hF hfix3 hstar
  refine ⟨by rw [hstep4], hphi3, hp3_rem,
    ifimRemedyRun_remedy_eq_empty hΔ hF hsup2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq_star p0 (by simp [Ω]), hφ_star_0]
  · rw [heq_star p1 (by simp [Ω]), hφ_star_1]
  · rw [heq_star p2 (by simp [Ω]), hφ_star_2]
  · rw [heq_star p3 (by simp [Ω]), hφ_star_3]
  · rw [heq_star p4 (by simp [Ω]), hφ_star_4]

end Example2

/-! ### 3. Example 3: Piecewise-Constant Fast/Slow Speed Field (Eq. 7) -/

section Example3

/-- Piecewise-constant propagation speed in Example 3 (Eq. 7): $F(x, y) = 1$ on
$[3, 7] \times [3, 7]$ and $F(x, y) = 0.01$ elsewhere. -/
def example3Speed (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 ∈ Set.Icc (3 : ℝ) 7 ∧ x 1 ∈ Set.Icc (3 : ℝ) 7 then 1 else 1 / 100

/-- Global uniform bounds $0.01 \le F_3(x) \le 1$ on $\mathbb{R}^2$. -/
theorem example3Speed_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    1 / 100 ≤ example3Speed x ∧ example3Speed x ≤ 1 := by
  rw [example3Speed]; split_ifs <;> norm_num

/-- Strict positivity $F_3(x) > 0$ everywhere on $\mathbb{R}^2$. -/
theorem example3Speed_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < example3Speed x :=
  lt_of_lt_of_le (by norm_num) (example3Speed_bounds x).1

/-- Inside the open fast square $(3, 7)^2$ away from a source center $c$, the unit-speed
radial crossing-time map solves `IsStationaryEikonalOn example3Speed`. -/
theorem example3_eikonal_fast_block (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    IsStationaryEikonalOn example3Speed (unitRadialCrossingTime c R)
      {x : EuclideanSpace ℝ (Fin 2) |
        x ≠ c ∧ x 0 ∈ Set.Ioo (3 : ℝ) 7 ∧ x 1 ∈ Set.Ioo (3 : ℝ) 7} := by
  rintro x ⟨hxc, hx0, hx1⟩
  have hF : example3Speed x = 1 := by
    rw [example3Speed]
    exact ite_eq_left_iff.mpr (fun hn ↦
      absurd ⟨Set.Ioo_subset_Icc_self hx0, Set.Ioo_subset_Icc_self hx1⟩ hn)
  have hrad := isStationaryEikonalOn_unitRadialCrossingTime c R x hxc
  refine ⟨hrad.1, ?_⟩
  rw [hrad.2, hF]

end Example3

/-! ### 4. Example 4: Obstacle Speed Field and Gradient-Descent Shortest Path (Eq. 8) -/

section Example4

/-- Obstacle speed function in Example 4 (Eq. 8): $F(x) = 0$ on $\mathrm{MAP}_{\mathrm{barrier}}$
and $F(x) = 1$ outside the barrier. -/
def example4Speed {X : Type*} (barrier : Set X) (x : X) : ℝ := by
  classical
  exact if x ∈ barrier then 0 else 1

/-- At any free grid node `x ∈ Ω \ S₀` inside `barrier`, `gridGodunovOp` with `example4Speed`
evaluates to `⊤`, isolating barrier nodes from characteristic propagation. -/
theorem example4_barrier_blocked {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (barrier : Set (GridCoord d)) (φ₀ φ : GridCoord d → WithTop ℝ) {x : GridCoord d}
    (hxΩ : x ∈ Ω) (hxS : x ∉ S₀) (hxB : x ∈ barrier) :
    gridGodunovOp Ω S₀ Δ (example4Speed barrier) φ₀ φ x = ⊤ := by
  refine gridGodunovOp_eq_top_of_speed_eq_zero Ω S₀ Δ (example4Speed barrier) φ₀ φ hxΩ hxS ?_
  simp [example4Speed, hxB]

/-- **Continuous gradient-descent steepest arrival-time decay (Example 4, Fig. 8)**:
wherever $\varphi$ solves the unit-speed Eikonal equation $\|\nabla \varphi\| = 1$ on $U$, any
gradient-descent trajectory $\dot{\gamma}(t) = -\nabla \varphi(\gamma(t))$ with $\gamma(t) \in U$
strictly decreases arrival time at unit rate $\frac{d}{dt}(\varphi \circ \gamma)(t) = -1$. -/
theorem example4_gradient_descent_strict_decrease {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {U : Set E}
    (heik : IsStationaryEikonalOn (fun _ ↦ 1) φ U) {γ : ℝ → E} {t : ℝ}
    (ht : γ t ∈ U) (hγ : HasDerivAt γ (-gradient φ (γ t)) t) :
    HasDerivAt (φ ∘ γ) (-1) t := by
  obtain ⟨hdiff, hnorm⟩ := heik (γ t) ht
  refine (hdiff.hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
  rw [← inner_gradient_left, inner_neg_right, real_inner_self_eq_norm_sq, hnorm]
  norm_num

end Example4

/-! ### 5. Example 5: Smooth Spatially Varying Speed Field (Eq. 9) -/

section Example5

/-- Smooth variable speed function in Example 5 (Eq. 9):
$F(x, y) = \sin^2(x) + \sin^2(y) + 0.3$. -/
def example5Speed (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x 0) ^ 2 + Real.sin (x 1) ^ 2 + 3 / 10

/-- Uniform global bounds $0.3 \le F_5(x) \le 2.3$ on $\mathbb{R}^2$. -/
theorem example5Speed_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    3 / 10 ≤ example5Speed x ∧ example5Speed x ≤ 23 / 10 := by
  rw [example5Speed]
  have h0_nn : 0 ≤ Real.sin (x 0) ^ 2 := sq_nonneg _
  have h1_nn : 0 ≤ Real.sin (x 1) ^ 2 := sq_nonneg _
  have h0_le : Real.sin (x 0) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 0)
  have h1_le : Real.sin (x 1) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 1)
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity $F_5(x) > 0$ everywhere on $\mathbb{R}^2$. -/
theorem example5Speed_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < example5Speed x :=
  lt_of_lt_of_le (by norm_num) (example5Speed_bounds x).1

/-- Smoothness ($C^\infty$) of `example5Speed` on $\mathbb{R}^2$. -/
theorem example5Speed_contDiff : ContDiff ℝ ⊤ example5Speed := by
  unfold example5Speed
  let e : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  have h0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp e).contDiff
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp e).contDiff
  exact (((Real.contDiff_sin.comp h0).pow 2).add ((Real.contDiff_sin.comp h1).pow 2)).add
    contDiff_const

/-- Discrete Godunov local well-posedness at every node with positive grid steps and at least
one finite neighbor under `example5Speed`. -/
theorem example5_discrete_wellPosed {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hm : ∃ ν, m ν ≠ ⊤) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃! t : ℝ, IsGodunovLocalRoot Δ m (example5Speed x) t :=
  existsUnique_isGodunovLocalRoot hΔ (example5Speed_pos x) hm

end Example5

end Papers.arxiv_2106_15869

end
end
