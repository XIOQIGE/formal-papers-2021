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

public import PaperLib.NumericalAnalysis.FiniteDifference.Eikonal.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete Cartesian Grid Operators, Causal Uniqueness, and Wavefront Stability

This module builds the $d$-dimensional Cartesian grid infrastructure underlying Section 2 and
Section 3 of Yuhao Huang's *Improved Fast Iterative Algorithm for Eikonal Equation for GPU
Computing* (`arXiv:2106.15869`):

1. **Axial neighborhood graph on $\mathbb{Z}^d$**: `GridCoord d`, `AreAxialNeighbors`,
   `axialNeighbors`, symmetry, irreflexivity, and equivalence with Manhattan distance
   $|i - k| + |j - \ell| = 1$ in 2D (Section 2.1).
2. **Discrete Godunov grid operator and fixed points**: `gridEval`, `axialNeighborMin`,
   `gridGodunovOp`, `IsGridGodunovFixedPoint`, `IsGridGodunovSupersolution`, order monotonicity,
   supersolution preservation, and zero-speed barrier isolation (Eq. 8).
3. **Causal uniqueness of discrete Godunov fixed points (`eq_of_isGridGodunovFixedPoint`)**:
   proof via minimal-value causal induction and `NumericalAnalysis.godunovLocal_eq_of_eq_on_lt`
   that two fixed points agreeing on the boundary set $S_0$ coincide on the entire grid $\Omega$.
4. **Minimal-value wavefront locking (`wavefront_lock_of_supersolution_step`)**:
   when a discrete supersolution $\varphi$ is updated downward to $\varphi'$ with every updated
   value bounded below by the minimum non-fixed residual $M = \min_{T(\varphi)(x) < \varphi(x)}
   T(\varphi)(x)$, every node already fixed at value $\le M$ remains fixed in $\varphi'$ and the
   minimizer $x_0$ itself becomes permanently fixed in $\varphi'$.

## Main declarations

- `Papers.arxiv_2106_15869.GridCoord`,
  `Papers.arxiv_2106_15869.AreAxialNeighbors`,
  `Papers.arxiv_2106_15869.areAxialNeighbors_fin2_iff`,
  `Papers.arxiv_2106_15869.axialNeighbors`,
  `Papers.arxiv_2106_15869.mem_axialNeighbors_iff`.
- `Papers.arxiv_2106_15869.gridEval`,
  `Papers.arxiv_2106_15869.axialNeighborMin`,
  `Papers.arxiv_2106_15869.gridGodunovOp`,
  `Papers.arxiv_2106_15869.IsGridGodunovFixedPoint`,
  `Papers.arxiv_2106_15869.IsGridGodunovSupersolution`,
  `Papers.arxiv_2106_15869.gridGodunovOp_mono`,
  `Papers.arxiv_2106_15869.IsGridGodunovSupersolution.step`,
  `Papers.arxiv_2106_15869.gridGodunovOp_eq_top_of_speed_eq_zero`.
- `Papers.arxiv_2106_15869.eq_of_isGridGodunovFixedPoint`.
- `Papers.arxiv_2106_15869.gridGodunovOp_eq_of_upwind_agree_and_ge`,
  `Papers.arxiv_2106_15869.wavefront_lock_of_supersolution_step`.

## Source correspondence

- `paper1.tex` (`arXiv:2106.15869`):
  - Section 2.1 (`|i - k| + |j - \ell| = 1`): `AreAxialNeighbors`, `areAxialNeighbors_fin2_iff`,
    `axialNeighbors`, `mem_axialNeighbors_iff`.
  - Section 1, Eq. (4) & Section 3.1.1, Eqs. (5)–(6): `axialNeighborMin`, `gridGodunovOp`,
    `IsGridGodunovFixedPoint`.
  - Section 3.1.2, Algorithm 2 (Steps 2 & 3 discrete comparison, uniqueness, and finite-step
    remedy termination): `gridGodunovOp_mono`, `IsGridGodunovSupersolution`,
    `eq_of_isGridGodunovFixedPoint`, `wavefront_lock_of_supersolution_step`.
  - Section 4, Example 4, Eq. (8) ($F = 0$ on barriers): `gridGodunovOp_eq_top_of_speed_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open PaperLib.NumericalAnalysis

namespace Papers.arxiv_2106_15869

/-! ### 1. Axial Neighborhood Graph on $\mathbb{Z}^d$ -/

section AxialGrid

/-- Integer lattice coordinates in dimension $d$. -/
abbrev GridCoord (d : ℕ) := Fin d → ℤ

/-- Two lattice nodes `x, y : GridCoord d` are axial neighbors if `y = x ± e_ν` for some
coordinate axis `ν : Fin d`. -/
@[expose]
def AreAxialNeighbors {d : ℕ} (x y : GridCoord d) : Prop :=
  ∃ ν : Fin d, y = x - Pi.single ν 1 ∨ y = x + Pi.single ν 1

/-- Symmetry of `AreAxialNeighbors`. -/
theorem areAxialNeighbors_symm {d : ℕ} {x y : GridCoord d} (h : AreAxialNeighbors x y) :
    AreAxialNeighbors y x := by
  rcases h with ⟨ν, rfl | rfl⟩
  · exact ⟨ν, Or.inr (sub_add_cancel x _).symm⟩
  · exact ⟨ν, Or.inl (add_sub_cancel_right x _).symm⟩

/-- Irreflexivity of `AreAxialNeighbors`. -/
theorem areAxialNeighbors_irrefl {d : ℕ} (x : GridCoord d) : ¬ AreAxialNeighbors x x := by
  rintro ⟨ν, h | h⟩
  · have hν := congrFun h ν; simp at hν; omega
  · have hν := congrFun h ν; simp at hν

/-- In dimension $d = 2$, `AreAxialNeighbors x y` is equivalent to the $\ell^1$ Manhattan
adjacency condition $|x_0 - y_0| + |x_1 - y_1| = 1$ (Section 2.1). -/
theorem areAxialNeighbors_fin2_iff (x y : GridCoord 2) :
    AreAxialNeighbors x y ↔ |x 0 - y 0| + |x 1 - y 1| = 1 := by
  constructor
  · rintro ⟨ν, rfl | rfl⟩ <;> fin_cases ν <;> simp
  · intro hsum
    have h0_nn : 0 ≤ |x 0 - y 0| := abs_nonneg _
    have h1_nn : 0 ≤ |x 1 - y 1| := abs_nonneg _
    have h0_le : |x 0 - y 0| ≤ 1 := by omega
    have h1_le : |x 1 - y 1| ≤ 1 := by omega
    rcases Int.abs_le_one_iff.mp h0_le with h0 | h0 | h0 <;>
      rcases Int.abs_le_one_iff.mp h1_le with h1 | h1 | h1 <;>
      simp [h0, h1] at hsum
    · refine ⟨1, Or.inl ?_⟩
      ext i; fin_cases i <;> simp <;> omega
    · refine ⟨1, Or.inr ?_⟩
      ext i; fin_cases i <;> simp <;> omega
    · refine ⟨0, Or.inl ?_⟩
      ext i; fin_cases i <;> simp <;> omega
    · refine ⟨0, Or.inr ?_⟩
      ext i; fin_cases i <;> simp <;> omega

/-- Finite set of axial neighbors of `x` inside a finite grid domain `Ω : Finset (GridCoord d)`. -/
def axialNeighbors {d : ℕ} (Ω : Finset (GridCoord d)) (x : GridCoord d) : Finset (GridCoord d) :=
  (Finset.univ.biUnion fun ν : Fin d ↦
    ({x - Pi.single ν 1, x + Pi.single ν 1} : Finset (GridCoord d))) ∩ Ω

/-- Membership characterization for `axialNeighbors Ω x`. -/
@[simp]
theorem mem_axialNeighbors_iff {d : ℕ} {Ω : Finset (GridCoord d)} {x y : GridCoord d} :
    y ∈ axialNeighbors Ω x ↔ y ∈ Ω ∧ AreAxialNeighbors x y := by
  simp only [axialNeighbors, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, AreAxialNeighbors, and_comm]

/-- Symmetry of `y ∈ axialNeighbors Ω x` when both `x, y ∈ Ω`. -/
theorem mem_axialNeighbors_symm {d : ℕ} {Ω : Finset (GridCoord d)} {x y : GridCoord d}
    (hx : x ∈ Ω) (hy : y ∈ axialNeighbors Ω x) : x ∈ axialNeighbors Ω y :=
  mem_axialNeighbors_iff.mpr ⟨hx, areAxialNeighbors_symm (mem_axialNeighbors_iff.mp hy).2⟩

end AxialGrid

/-! ### 2. Discrete Godunov Grid Operator, Monotonicity, and Fixed Points -/

section GridGodunovOperator

/-- Evaluates a grid function `φ` on `Ω`, returning `⊤` outside `Ω`. -/
@[expose]
def gridEval {d : ℕ} (Ω : Finset (GridCoord d)) (φ : GridCoord d → WithTop ℝ)
    (x : GridCoord d) : WithTop ℝ :=
  if x ∈ Ω then φ x else ⊤

theorem gridEval_def {d : ℕ} (Ω : Finset (GridCoord d)) (φ : GridCoord d → WithTop ℝ)
    (x : GridCoord d) :
    gridEval Ω φ x = if x ∈ Ω then φ x else ⊤ := rfl

/-- Axial neighbor minimum
$\min(\varphi(x - e_\nu), \varphi(x + e_\nu)) \in \mathrm{WithTop}\,\mathbb{R}$ masked to `Ω`
(corresponding to $\phi^{xmin}, \phi^{ymin}, \phi^{zmin}$ in Eqs. 4–6). -/
@[expose]
def axialNeighborMin {d : ℕ} (Ω : Finset (GridCoord d)) (φ : GridCoord d → WithTop ℝ)
    (x : GridCoord d) (ν : Fin d) : WithTop ℝ :=
  min (gridEval Ω φ (x - Pi.single ν 1)) (gridEval Ω φ (x + Pi.single ν 1))

theorem axialNeighborMin_def {d : ℕ} (Ω : Finset (GridCoord d)) (φ : GridCoord d → WithTop ℝ)
    (x : GridCoord d) (ν : Fin d) :
    axialNeighborMin Ω φ x ν =
      min (gridEval Ω φ (x - Pi.single ν 1)) (gridEval Ω φ (x + Pi.single ν 1)) := rfl

/-- Pointwise discrete Godunov update operator on a grid `Ω` with Dirichlet boundary set `S₀`,
boundary values `φ₀`, axial step sizes `Δ`, and local speed `F`. -/
def gridGodunovOp {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ φ : GridCoord d → WithTop ℝ) (x : GridCoord d) : WithTop ℝ :=
  if x ∈ S₀ then φ₀ x
  else if x ∈ Ω then godunovLocal Δ (axialNeighborMin Ω φ x) (F x)
  else ⊤

/-- Predicate asserting that `φ` is a discrete Godunov fixed point on `Ω` matching `φ₀` on `S₀`. -/
@[expose]
def IsGridGodunovFixedPoint {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ φ : GridCoord d → WithTop ℝ) : Prop :=
  ∀ x ∈ Ω, gridGodunovOp Ω S₀ Δ F φ₀ φ x = φ x

/-- Predicate asserting that `φ` is a discrete Godunov supersolution on `Ω` matching `φ₀` on
`S₀`. -/
@[expose]
def IsGridGodunovSupersolution {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ φ : GridCoord d → WithTop ℝ) : Prop :=
  (∀ x ∈ S₀, φ x = φ₀ x) ∧ ∀ x ∈ Ω, gridGodunovOp Ω S₀ Δ F φ₀ φ x ≤ φ x

/-- At a boundary node `x ∈ S₀`, `gridGodunovOp` returns `φ₀ x`. -/
@[simp]
theorem gridGodunovOp_of_mem_boundary {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ φ : GridCoord d → WithTop ℝ) {x : GridCoord d} (hx : x ∈ S₀) :
    gridGodunovOp Ω S₀ Δ F φ₀ φ x = φ₀ x := by
  simp [gridGodunovOp, hx]

/-- At an interior free node `x ∈ Ω \ S₀`, `gridGodunovOp` applies `godunovLocal`. -/
theorem gridGodunovOp_of_mem_free {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ φ : GridCoord d → WithTop ℝ) {x : GridCoord d}
    (hxΩ : x ∈ Ω) (hxS : x ∉ S₀) :
    gridGodunovOp Ω S₀ Δ F φ₀ φ x = godunovLocal Δ (axialNeighborMin Ω φ x) (F x) := by
  simp [gridGodunovOp, hxΩ, hxS]

/-- At an impermeable barrier node `x ∈ Ω \ S₀` with `F x = 0` (Example 4, Eq. 8),
`gridGodunovOp` returns `⊤`, preventing characteristic propagation through barriers. -/
theorem gridGodunovOp_eq_top_of_speed_eq_zero {d : ℕ} (Ω S₀ : Finset (GridCoord d))
    (Δ : Fin d → ℝ) (F : GridCoord d → ℝ) (φ₀ φ : GridCoord d → WithTop ℝ) {x : GridCoord d}
    (hxΩ : x ∈ Ω) (hxS : x ∉ S₀) (hF : F x = 0) :
    gridGodunovOp Ω S₀ Δ F φ₀ φ x = ⊤ := by
  rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ φ hxΩ hxS, hF]
  exact godunovLocal_eq_top_of_nonpos_speed _ _ le_rfl

/-- Order monotonicity of `axialNeighborMin` on `Ω`. -/
theorem axialNeighborMin_mono {d : ℕ} (Ω : Finset (GridCoord d))
    {φ₁ φ₂ : GridCoord d → WithTop ℝ} (hle : ∀ x ∈ Ω, φ₁ x ≤ φ₂ x)
    (x : GridCoord d) (ν : Fin d) :
    axialNeighborMin Ω φ₁ x ν ≤ axialNeighborMin Ω φ₂ x ν := by
  rw [axialNeighborMin, axialNeighborMin]
  refine min_le_min ?_ ?_
  · rw [gridEval, gridEval]; split_ifs with h
    · exact hle _ h
    · exact le_rfl
  · rw [gridEval, gridEval]; split_ifs with h
    · exact hle _ h
    · exact le_rfl

/-- **Order monotonicity (discrete comparison principle)** of `gridGodunovOp` on `Ω`:
when `Δ ν > 0` and `F x > 0` on `Ω \ S₀`, `φ₁ ≤ φ₂` on `Ω` implies
`gridGodunovOp ... φ₁ ≤ gridGodunovOp ... φ₂` on `Ω`. -/
theorem gridGodunovOp_mono {d : ℕ} {Ω S₀ : Finset (GridCoord d)} {Δ : Fin d → ℝ}
    {F : GridCoord d → ℝ} (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x)
    (φ₀ : GridCoord d → WithTop ℝ) {φ₁ φ₂ : GridCoord d → WithTop ℝ}
    (hle : ∀ x ∈ Ω, φ₁ x ≤ φ₂ x) (x : GridCoord d) (hx : x ∈ Ω) :
    gridGodunovOp Ω S₀ Δ F φ₀ φ₁ x ≤ gridGodunovOp Ω S₀ Δ F φ₀ φ₂ x := by
  by_cases hxS : x ∈ S₀
  · simp [hxS]
  · rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ φ₁ hx hxS,
      gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ φ₂ hx hxS]
    exact godunovLocal_mono hΔ (hF x hx hxS) (axialNeighborMin_mono Ω hle x)

/-- Applying `gridGodunovOp` to a discrete supersolution produces a smaller discrete
supersolution. -/
theorem IsGridGodunovSupersolution.step {d : ℕ} {Ω S₀ : Finset (GridCoord d)} {Δ : Fin d → ℝ}
    {F : GridCoord d → ℝ} {φ₀ φ : GridCoord d → WithTop ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x)
    (hsup : IsGridGodunovSupersolution Ω S₀ Δ F φ₀ φ) :
    IsGridGodunovSupersolution Ω S₀ Δ F φ₀ (gridGodunovOp Ω S₀ Δ F φ₀ φ) := by
  refine ⟨fun x hxS ↦ gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ φ hxS, fun x hxΩ ↦ ?_⟩
  exact gridGodunovOp_mono hΔ hF φ₀ hsup.2 x hxΩ

/-- Every discrete Godunov fixed point is a discrete Godunov supersolution. -/
theorem IsGridGodunovFixedPoint.toSupersolution {d : ℕ} {Ω S₀ : Finset (GridCoord d)}
    {Δ : Fin d → ℝ} {F : GridCoord d → ℝ} {φ₀ φ : GridCoord d → WithTop ℝ}
    (hS : S₀ ⊆ Ω) (hfix : IsGridGodunovFixedPoint Ω S₀ Δ F φ₀ φ) :
    IsGridGodunovSupersolution Ω S₀ Δ F φ₀ φ := by
  refine ⟨fun x hxS ↦ ?_, fun x hxΩ ↦ (hfix x hxΩ).le⟩
  rw [← hfix x (hS hxS), gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ φ hxS]

end GridGodunovOperator

/-! ### 3. Upwind Truncation Transfer, Causal Uniqueness, and Wavefront Locking -/

section CausalUniquenessAndWavefront

/-- Grid-level upwind truncation invariance: if `gridGodunovOp ... ψ₁ x = (t : WithTop ℝ)` at a
free node `x ∈ Ω \ S₀`, and `ψ₂` agrees with `ψ₁` on all axial neighbors in `Ω` with
`ψ₁ y < t` while staying at least `t` on neighbors with `t ≤ ψ₁ y`, then
`gridGodunovOp ... ψ₂ x = (t : WithTop ℝ)`. -/
theorem gridGodunovOp_eq_of_upwind_agree_and_ge {d : ℕ} {Ω S₀ : Finset (GridCoord d)}
    {Δ : Fin d → ℝ} {F : GridCoord d → ℝ} (hΔ : ∀ ν, 0 < Δ ν)
    (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x) (φ₀ ψ₁ ψ₂ : GridCoord d → WithTop ℝ)
    {x : GridCoord d} (hxΩ : x ∈ Ω) (hxS : x ∉ S₀) {t : ℝ}
    (h₁ : gridGodunovOp Ω S₀ Δ F φ₀ ψ₁ x = (t : WithTop ℝ))
    (hlt : ∀ y ∈ axialNeighbors Ω x, ψ₁ y < (t : WithTop ℝ) → ψ₂ y = ψ₁ y)
    (hge : ∀ y ∈ axialNeighbors Ω x, (t : WithTop ℝ) ≤ ψ₁ y → (t : WithTop ℝ) ≤ ψ₂ y) :
    gridGodunovOp Ω S₀ Δ F φ₀ ψ₂ x = (t : WithTop ℝ) := by
  rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ ψ₁ hxΩ hxS] at h₁
  rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ ψ₂ hxΩ hxS]
  refine godunovLocal_eq_of_eq_on_lt hΔ (hF x hxΩ hxS) h₁ (fun ν hν ↦ ?_) (fun ν hν ↦ ?_)
  · rw [axialNeighborMin] at hν ⊢
    have heval_lt : ∀ w : GridCoord d, AreAxialNeighbors x w →
        gridEval Ω ψ₁ w < (t : WithTop ℝ) → gridEval Ω ψ₂ w = gridEval Ω ψ₁ w := by
      intro w hxw hw
      dsimp only [gridEval] at hw ⊢
      split_ifs at hw ⊢ with hwΩ
      · exact hlt w (mem_axialNeighbors_iff.mpr ⟨hwΩ, hxw⟩) hw
      · rfl
    have heval_ge : ∀ w : GridCoord d, AreAxialNeighbors x w →
        (t : WithTop ℝ) ≤ gridEval Ω ψ₁ w → (t : WithTop ℝ) ≤ gridEval Ω ψ₂ w := by
      intro w hxw hw
      dsimp only [gridEval] at hw ⊢
      split_ifs at hw ⊢ with hwΩ
      · exact hge w (mem_axialNeighbors_iff.mpr ⟨hwΩ, hxw⟩) hw
      · exact le_top
    set a₁ := gridEval Ω ψ₁ (x - Pi.single ν 1)
    set b₁ := gridEval Ω ψ₁ (x + Pi.single ν 1)
    set a₂ := gridEval Ω ψ₂ (x - Pi.single ν 1)
    set b₂ := gridEval Ω ψ₂ (x + Pi.single ν 1)
    change min a₂ b₂ = min a₁ b₁
    rcases le_total a₁ b₁ with hab | hba
    · have ha₁ : a₁ < (t : WithTop ℝ) := by rwa [min_eq_left hab] at hν
      have ha₂ : a₂ = a₁ := heval_lt _ ⟨ν, Or.inl rfl⟩ ha₁
      rcases lt_or_ge b₁ (t : WithTop ℝ) with hb₁ | hb₁
      · have hb₂ : b₂ = b₁ := heval_lt _ ⟨ν, Or.inr rfl⟩ hb₁
        rw [ha₂, hb₂]
      · have hb₂ : (t : WithTop ℝ) ≤ b₂ := heval_ge _ ⟨ν, Or.inr rfl⟩ hb₁
        rw [min_eq_left hab, min_eq_left (ha₂ ▸ le_trans ha₁.le hb₂), ha₂]
    · have hb₁ : b₁ < (t : WithTop ℝ) := by rwa [min_eq_right hba] at hν
      have hb₂ : b₂ = b₁ := heval_lt _ ⟨ν, Or.inr rfl⟩ hb₁
      rcases lt_or_ge a₁ (t : WithTop ℝ) with ha₁ | ha₁
      · have ha₂ : a₂ = a₁ := heval_lt _ ⟨ν, Or.inl rfl⟩ ha₁
        rw [ha₂, hb₂]
      · have ha₂ : (t : WithTop ℝ) ≤ a₂ := heval_ge _ ⟨ν, Or.inl rfl⟩ ha₁
        rw [min_eq_right hba, min_eq_right (hb₂ ▸ le_trans hb₁.le ha₂), hb₂]
  · rw [axialNeighborMin] at hν ⊢
    obtain ⟨hm, hp⟩ := le_min_iff.mp hν
    refine le_min ?_ ?_
    · dsimp only [gridEval] at hm ⊢
      split_ifs at hm ⊢ with hym
      · exact hge _ (mem_axialNeighbors_iff.mpr ⟨hym, ⟨ν, Or.inl rfl⟩⟩) hm
      · exact le_top
    · dsimp only [gridEval] at hp ⊢
      split_ifs at hp ⊢ with hyp
      · exact hge _ (mem_axialNeighbors_iff.mpr ⟨hyp, ⟨ν, Or.inr rfl⟩⟩) hp
      · exact le_top

/-- **Uniqueness of discrete Godunov fixed points**: on any finite grid `Ω` with Dirichlet
boundary set `S₀ ⊆ Ω`, positive axial steps `Δ ν > 0`, and positive speeds `F x > 0` on
`Ω \ S₀`, any two fixed points of `gridGodunovOp` agree identically on `Ω`. -/
theorem eq_of_isGridGodunovFixedPoint {d : ℕ} {Ω S₀ : Finset (GridCoord d)} {Δ : Fin d → ℝ}
    {F : GridCoord d → ℝ} {φ₀ φ₁ φ₂ : GridCoord d → WithTop ℝ}
    (hS : S₀ ⊆ Ω) (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x)
    (h₁ : IsGridGodunovFixedPoint Ω S₀ Δ F φ₀ φ₁)
    (h₂ : IsGridGodunovFixedPoint Ω S₀ Δ F φ₀ φ₂) :
    ∀ x ∈ Ω, φ₁ x = φ₂ x := by
  by_contra! hex
  let diff : Finset (GridCoord d) := Ω.filter (fun x ↦ φ₁ x ≠ φ₂ x)
  have hdiff : diff.Nonempty := by
    rcases hex with ⟨x, hxΩ, hne⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxΩ, hne⟩⟩
  obtain ⟨x, hx_diff, hx_min⟩ :=
    Finset.exists_min_image diff (fun y ↦ min (φ₁ y) (φ₂ y)) hdiff
  obtain ⟨hxΩ, hne⟩ := Finset.mem_filter.mp hx_diff
  have hxS : x ∉ S₀ := by
    intro hxS
    have heq₁ : φ₁ x = φ₀ x := by
      rw [← h₁ x (hS hxS), gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ φ₁ hxS]
    have heq₂ : φ₂ x = φ₀ x := by
      rw [← h₂ x (hS hxS), gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ φ₂ hxS]
    exact hne (heq₁.trans heq₂.symm)
  have hagree_lt : ∀ y ∈ Ω, min (φ₁ y) (φ₂ y) < min (φ₁ x) (φ₂ x) → φ₁ y = φ₂ y := by
    intro y hyΩ hlt_min
    by_contra hne_y
    have hy_diff : y ∈ diff := Finset.mem_filter.mpr ⟨hyΩ, hne_y⟩
    exact not_lt_of_ge (hx_min y hy_diff) hlt_min
  suffices hstep : ∀ (ψ₁ ψ₂ : GridCoord d → WithTop ℝ),
      IsGridGodunovFixedPoint Ω S₀ Δ F φ₀ ψ₁ →
      IsGridGodunovFixedPoint Ω S₀ Δ F φ₀ ψ₂ →
      (∀ y ∈ Ω, min (ψ₁ y) (ψ₂ y) < min (ψ₁ x) (ψ₂ x) → ψ₁ y = ψ₂ y) →
      ψ₁ x < ψ₂ x → False by
    rcases lt_trichotomy (φ₁ x) (φ₂ x) with hlt | heq | hgt
    · exact hstep φ₁ φ₂ h₁ h₂ hagree_lt hlt
    · exact hne heq
    · refine hstep φ₂ φ₁ h₂ h₁ (fun y hyΩ hlt_min ↦ ?_) hgt
      rw [min_comm] at hlt_min
      rw [min_comm (φ₂ x) (φ₁ x)] at hlt_min
      exact (hagree_lt y hyΩ hlt_min).symm
  intro ψ₁ ψ₂ hp₁ hp₂ hagree hlt
  have hlt_top : ψ₁ x < ⊤ := lt_of_lt_of_le hlt le_top
  obtain ⟨t, ht_eq⟩ : ∃ t : ℝ, (t : WithTop ℝ) = ψ₁ x := WithTop.ne_top_iff_exists.mp hlt_top.ne
  have hmin_x : min (ψ₁ x) (ψ₂ x) = (t : WithTop ℝ) := by
    rw [min_eq_left hlt.le, ht_eq]
  have hgod₁ : gridGodunovOp Ω S₀ Δ F φ₀ ψ₁ x = (t : WithTop ℝ) := (hp₁ x hxΩ).trans ht_eq.symm
  have hgod₂ : gridGodunovOp Ω S₀ Δ F φ₀ ψ₂ x = (t : WithTop ℝ) := by
    refine gridGodunovOp_eq_of_upwind_agree_and_ge hΔ hF φ₀ ψ₁ ψ₂ hxΩ hxS hgod₁
      (fun y hy hlt_y ↦ ?_) (fun y hy hge_y ↦ ?_)
    · have hyΩ : y ∈ Ω := (mem_axialNeighbors_iff.mp hy).1
      have hmin_y : min (ψ₁ y) (ψ₂ y) < min (ψ₁ x) (ψ₂ x) := by
        rw [hmin_x]; exact lt_of_le_of_lt (min_le_left _ _) hlt_y
      exact (hagree y hyΩ hmin_y).symm
    · have hyΩ : y ∈ Ω := (mem_axialNeighbors_iff.mp hy).1
      by_contra! hlt_y
      have hmin_y : min (ψ₁ y) (ψ₂ y) < min (ψ₁ x) (ψ₂ x) := by
        rw [hmin_x]; exact lt_of_le_of_lt (min_le_right _ _) hlt_y
      have heq_y := hagree y hyΩ hmin_y
      rw [← heq_y] at hlt_y
      exact not_lt_of_ge hge_y hlt_y
  have hψ₂_eq : ψ₂ x = (t : WithTop ℝ) := (hp₂ x hxΩ).symm.trans hgod₂
  rw [← ht_eq, hψ₂_eq] at hlt
  exact lt_irrefl _ hlt

/-- **Minimal-value wavefront locking**: let `φ` be a discrete supersolution on `Ω` with at least
one strictly decreasing free node, and let `x₀ ∈ Ω \ S₀` achieve the minimum updated value
`M = gridGodunovOp ... φ x₀ < φ x₀` among all strictly decreasing free nodes. For any successor
grid function `φ'` satisfying:
1. `φ' y = φ y` whenever `gridGodunovOp ... φ y = φ y`,
2. `M ≤ φ' y` whenever `gridGodunovOp ... φ y < φ y`, and
3. `φ' x₀ = M`,
every node `y ∈ Ω` that was already fixed (`gridGodunovOp ... φ y = φ y`) with `φ y ≤ M` remains
fixed in `φ'` (`gridGodunovOp ... φ' y = φ' y`), AND `x₀` itself becomes permanently fixed in
`φ'` (`gridGodunovOp ... φ' x₀ = φ' x₀`). -/
theorem wavefront_lock_of_supersolution_step {d : ℕ} {Ω S₀ : Finset (GridCoord d)}
    {Δ : Fin d → ℝ} {F : GridCoord d → ℝ} {φ₀ φ φ' : GridCoord d → WithTop ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x)
    (hsup : IsGridGodunovSupersolution Ω S₀ Δ F φ₀ φ)
    {x₀ : GridCoord d} (hx₀Ω : x₀ ∈ Ω) (hx₀S : x₀ ∉ S₀)
    (hx₀_dec : gridGodunovOp Ω S₀ Δ F φ₀ φ x₀ < φ x₀)
    (hmin : ∀ z ∈ Ω, z ∉ S₀ → gridGodunovOp Ω S₀ Δ F φ₀ φ z < φ z →
      gridGodunovOp Ω S₀ Δ F φ₀ φ x₀ ≤ gridGodunovOp Ω S₀ Δ F φ₀ φ z)
    (hfix_keep : ∀ y ∈ Ω, gridGodunovOp Ω S₀ Δ F φ₀ φ y = φ y → φ' y = φ y)
    (hdec_ge : ∀ y ∈ Ω, gridGodunovOp Ω S₀ Δ F φ₀ φ y < φ y →
      gridGodunovOp Ω S₀ Δ F φ₀ φ x₀ ≤ φ' y)
    (hx₀_set : φ' x₀ = gridGodunovOp Ω S₀ Δ F φ₀ φ x₀) :
    (∀ y ∈ Ω, gridGodunovOp Ω S₀ Δ F φ₀ φ y = φ y →
      φ y ≤ gridGodunovOp Ω S₀ Δ F φ₀ φ x₀ →
      gridGodunovOp Ω S₀ Δ F φ₀ φ' y = φ' y) ∧
    gridGodunovOp Ω S₀ Δ F φ₀ φ' x₀ = φ' x₀ := by
  set M : WithTop ℝ := gridGodunovOp Ω S₀ Δ F φ₀ φ x₀
  have hM_lt_top : M < ⊤ := lt_of_lt_of_le hx₀_dec le_top
  have hupwind_transfer : ∀ {y : GridCoord d}, y ∈ Ω → y ∉ S₀ →
      gridGodunovOp Ω S₀ Δ F φ₀ φ y ≤ M →
      gridGodunovOp Ω S₀ Δ F φ₀ φ' y = gridGodunovOp Ω S₀ Δ F φ₀ φ y := by
    intro y hyΩ hyS hy_le_M
    have hy_lt_top : gridGodunovOp Ω S₀ Δ F φ₀ φ y < ⊤ := lt_of_le_of_lt hy_le_M hM_lt_top
    obtain ⟨t, ht_eq⟩ : ∃ t : ℝ, (t : WithTop ℝ) = gridGodunovOp Ω S₀ Δ F φ₀ φ y :=
      WithTop.ne_top_iff_exists.mp hy_lt_top.ne
    rw [← ht_eq]
    refine gridGodunovOp_eq_of_upwind_agree_and_ge hΔ hF φ₀ φ φ' hyΩ hyS ht_eq.symm
      (fun z hz hlt_z ↦ ?_) (fun z hz hge_z ↦ ?_)
    · have hzΩ : z ∈ Ω := (mem_axialNeighbors_iff.mp hz).1
      have hfix_z : gridGodunovOp Ω S₀ Δ F φ₀ φ z = φ z := by
        rcases lt_or_eq_of_le (hsup.2 z hzΩ) with hdec_z | hfix_z
        · have hzS : z ∉ S₀ := fun hzS ↦ by
            have heq := (gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ φ hzS).trans (hsup.1 z hzS).symm
            rw [heq] at hdec_z; exact lt_irrefl _ hdec_z
          have hM_le := hmin z hzΩ hzS hdec_z
          have ht_le_M : (t : WithTop ℝ) ≤ M := ht_eq.symm ▸ hy_le_M
          exact absurd (lt_trans hlt_z (lt_of_le_of_lt (le_trans ht_le_M hM_le) hdec_z))
            (lt_irrefl (φ z))
        · exact hfix_z
      exact hfix_keep z hzΩ hfix_z
    · have hzΩ : z ∈ Ω := (mem_axialNeighbors_iff.mp hz).1
      rcases lt_or_eq_of_le (hsup.2 z hzΩ) with hdec_z | hfix_z
      · have hM_le : M ≤ φ' z := hdec_ge z hzΩ hdec_z
        have ht_le_M : (t : WithTop ℝ) ≤ M := ht_eq.symm ▸ hy_le_M
        exact le_trans ht_le_M hM_le
      · rw [hfix_keep z hzΩ hfix_z]; exact hge_z
  refine ⟨fun y hyΩ hfix_y hy_le_M ↦ ?_, ?_⟩
  · by_cases hyS : y ∈ S₀
    · rw [gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ φ' hyS,
        hfix_keep y hyΩ hfix_y, hsup.1 y hyS]
    · rw [hfix_keep y hyΩ hfix_y,
        hupwind_transfer hyΩ hyS (hfix_y.symm ▸ hy_le_M), hfix_y]
  · rw [hx₀_set]
    exact hupwind_transfer hx₀Ω hx₀S le_rfl

end CausalUniquenessAndWavefront

end Papers.arxiv_2106_15869

end
end
