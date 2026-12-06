module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Kheirfam, "A new search direction for
   full-Newton step infeasible interior-point method in linear optimization", arXiv:2102.07223v1,
   https://arxiv.org/abs/2102.07223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import PaperLib.Optimization.LinearProgramming.StandardForm

import PaperLib.Optimization.Conic.FinitelyGenerated
import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Preliminaries: Standard-Form Duality, Perturbed Problems, and Central Path

This module formalizes the preliminary primal–dual linear optimization framework, perturbed
problem family, interior-point condition characterization, and central-path existence, uniqueness,
and square-root reformulation for the full-Newton step infeasible interior-point method of
B. Kheirfam (`arXiv:2102.07223v1`):

1. **Standard-form dual with explicit slack `s`**: dual slack feasibility (`IsDualSlackFeasible`),
   strict dual slack feasibility (`IsStrictDualSlackFeasible`), dual slack optimality
   (`IsDualSlackOptimal`), equivalence with multiplier-only `LinearProgramming` predicates, and
   strong-duality complementary slackness (`optimal_compSlack_eq_zero`) for arbitrary primal and
   dual optimal solutions.
2. **Infinity-norm box bound**: equivalence (`norm_pair_le_iff_box`) between the joint supremum
   norm bound `‖(xStar, sStar)‖ ≤ ξ` on primal–dual feasible vectors and coordinatewise box bounds
   `0 ≤ xStar ≤ ξ e`, `0 ≤ sStar ≤ ξ e`.
3. **`ε`-optimal solutions**: maximum complementarity-and-residual accuracy measure
   (`residualGapMax`) and `ε`-solution predicate (`IsEpsSolution`).
4. **Initial iterate, residuals, and perturbed problems `(P_ν)` and `(D_ν)`**: canonical starting
   point `(initX ξ, initY, initS ξ) = ξ (e, 0, e)`, initial primal/dual residuals (`rB0`, `rC0`),
   perturbed right-hand sides and objectives (`perturbedB`, `perturbedC`), the interior-point
   condition (`SatisfiesIPC`), and strict feasibility at `ν = 1` (`satisfiesIPC_perturbed_one`).
5. **Feasibility equivalence with perturbed IPC**: primal–dual feasibility holds if and only if
   `(P_ν)` and `(D_ν)` satisfy the interior-point condition for every `ν ∈ (0, 1]`
   (`feasible_iff_forall_perturbed_satisfiesIPC`).
6. **Central path existence and uniqueness**: existence and uniqueness of the central-path triple
   under full row rank and the interior-point condition (`existsUnique_isCentralPathPoint`),
   nonnegative-orthant equivalence (`isCentralPathPoint_iff_nonneg`), and specialization to the
   perturbed problems (`existsUnique_perturbed_centralPath`,
   `existsUnique_perturbed_centralPath_nonneg`).
7. **Square-root central path reformulation**: algebraic equivalence between `x s = μ e`,
   `x s / μ = e`, `√(x s / μ) = e`, and `x s / μ = √(x s / μ)` on the positive orthant
   (`compSlack_eq_mu_iff_div_eq_one`, `compSlack_eq_mu_iff_sqrt_div_eq_one`,
   `compSlack_eq_mu_iff_div_eq_sqrt_div`, `isCentralPathPoint_iff_div_eq_sqrt_div`).

## Main declarations

- `Papers.arxiv_2102_07223.IsDualSlackFeasible`,
  `Papers.arxiv_2102_07223.IsStrictDualSlackFeasible`,
  `Papers.arxiv_2102_07223.IsDualSlackOptimal`,
  `Papers.arxiv_2102_07223.optimal_compSlack_eq_zero`.
- `Papers.arxiv_2102_07223.norm_pair_le_iff_box`.
- `Papers.arxiv_2102_07223.residualGapMax`,
  `Papers.arxiv_2102_07223.IsEpsSolution`.
- `Papers.arxiv_2102_07223.initX`, `Papers.arxiv_2102_07223.initY`,
  `Papers.arxiv_2102_07223.initS`, `Papers.arxiv_2102_07223.rB0`,
  `Papers.arxiv_2102_07223.rC0`, `Papers.arxiv_2102_07223.perturbedB`,
  `Papers.arxiv_2102_07223.perturbedC`, `Papers.arxiv_2102_07223.SatisfiesIPC`,
  `Papers.arxiv_2102_07223.satisfiesIPC_perturbed_one`.
- `Papers.arxiv_2102_07223.feasible_iff_forall_perturbed_satisfiesIPC`.
- `Papers.arxiv_2102_07223.existsUnique_isCentralPathPoint`,
  `Papers.arxiv_2102_07223.existsUnique_perturbed_centralPath`,
  `Papers.arxiv_2102_07223.isCentralPathPoint_iff_nonneg`,
  `Papers.arxiv_2102_07223.existsUnique_perturbed_centralPath_nonneg`.
- `Papers.arxiv_2102_07223.compSlack_eq_mu_iff_div_eq_one`,
  `Papers.arxiv_2102_07223.compSlack_eq_mu_iff_sqrt_div_eq_one`,
  `Papers.arxiv_2102_07223.compSlack_eq_mu_iff_div_eq_sqrt_div`,
  `Papers.arxiv_2102_07223.isCentralPathPoint_iff_div_eq_sqrt_div`.

## Source correspondence

Corresponds to Section 2 (`main.tex:135–210`) of `main.tex`:
- Standard-form problems `(P)` and `(D)` (lines 136–145): `IsDualSlackFeasible`,
  `IsStrictDualSlackFeasible`, `IsDualSlackOptimal`, `optimal_compSlack_eq_zero`.
- Equation `(1)` (`main.tex:153–155`): `norm_pair_le_iff_box`.
- `ε`-solutions (lines 156–159): `residualGapMax`, `IsEpsSolution`.
- Perturbed problems `(P_ν)` and `(D_ν)` and initial IPC at `ν = 1` (lines 159–174):
  `initX`, `initY`, `initS`, `rB0`, `rC0`, `perturbedB`, `perturbedC`, `SatisfiesIPC`,
  `satisfiesIPC_perturbed_one`.
- Lemma 1 (`main.tex:175–179`): `feasible_iff_forall_perturbed_satisfiesIPC`.
- Perturbed central path `(2)`–`(4)` (`main.tex:183–189`):
  `existsUnique_isCentralPathPoint`, `existsUnique_perturbed_centralPath`,
  `isCentralPathPoint_iff_nonneg`, `existsUnique_perturbed_centralPath_nonneg`.
- Square-root central path `(5)`–`(8)` (`main.tex:195–207`):
  `compSlack_eq_mu_iff_div_eq_one`, `compSlack_eq_mu_iff_sqrt_div_eq_one`,
  `compSlack_eq_mu_iff_div_eq_sqrt_div`, `isCentralPathPoint_iff_div_eq_sqrt_div`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2102_07223

/-! ### 1. Standard-Form Dual with Explicit Slack `s` -/

section DualSlackForm

variable {m n : Type*}

/-- Dual feasibility in explicit slack form for a standard-form linear program:
`Aᵀ *ᵥ y + s = c` and `0 ≤ s j` for all `j`. -/
@[expose] def IsDualSlackFeasible [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ)
    (s : n → ℝ) : Prop :=
  Aᵀ *ᵥ y + s = c ∧ ∀ j, 0 ≤ s j

/-- Definitional unfolding of `IsDualSlackFeasible`. -/
theorem isDualSlackFeasible_def [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ)
    (s : n → ℝ) :
    IsDualSlackFeasible A c y s = (Aᵀ *ᵥ y + s = c ∧ ∀ j, 0 ≤ s j) := rfl

/-- Characterization of `IsDualSlackFeasible`. -/
@[simp, grind =] theorem isDualSlackFeasible_iff [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ}
    {y : m → ℝ} {s : n → ℝ} :
    IsDualSlackFeasible A c y s ↔ Aᵀ *ᵥ y + s = c ∧ ∀ j, 0 ≤ s j := Iff.rfl

/-- Dual equality constraint `Aᵀ *ᵥ y + s = c` for a slack-feasible pair `(y, s)`. -/
theorem IsDualSlackFeasible.eq_c [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ}
    {s : n → ℝ} (hd : IsDualSlackFeasible A c y s) : Aᵀ *ᵥ y + s = c := hd.1

/-- Coordinatewise nonnegativity `0 ≤ s j` for a slack-feasible pair `(y, s)`. -/
theorem IsDualSlackFeasible.nonneg [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ}
    {s : n → ℝ} (hd : IsDualSlackFeasible A c y s) (j : n) : 0 ≤ s j := hd.2 j

/-- Explicit-slack dual feasibility `(y, s)` is equivalent to
`s = LinearProgramming.dualSlack A c y` together with `LinearProgramming.IsDualFeasible A c y`. -/
theorem isDualSlackFeasible_iff_isDualFeasible [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ}
    {y : m → ℝ} {s : n → ℝ} :
    IsDualSlackFeasible A c y s ↔
      s = LinearProgramming.dualSlack A c y ∧ LinearProgramming.IsDualFeasible A c y := by
  rw [isDualSlackFeasible_iff, LinearProgramming.isDualFeasible_iff_dualSlack_nonneg]
  refine ⟨fun ⟨heq, hs⟩ ↦ ?_, fun ⟨hsEq, hs⟩ ↦
    ⟨by rw [hsEq]; exact LinearProgramming.transpose_mulVec_add_dualSlack A c y, hsEq ▸ hs⟩⟩
  have hsEq : s = LinearProgramming.dualSlack A c y := by
    rw [LinearProgramming.dualSlack_def, ← heq, add_sub_cancel_left]
  exact ⟨hsEq, hsEq ▸ hs⟩

/-- Strict dual feasibility in explicit slack form for a standard-form linear program:
`Aᵀ *ᵥ y + s = c` and `0 < s j` for all `j`. -/
@[expose]
def IsStrictDualSlackFeasible [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ)
    (s : n → ℝ) : Prop :=
  Aᵀ *ᵥ y + s = c ∧ ∀ j, 0 < s j

/-- Definitional unfolding of `IsStrictDualSlackFeasible`. -/
theorem isStrictDualSlackFeasible_def [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ)
    (s : n → ℝ) :
    IsStrictDualSlackFeasible A c y s = (Aᵀ *ᵥ y + s = c ∧ ∀ j, 0 < s j) := rfl

/-- Characterization of `IsStrictDualSlackFeasible`. -/
@[simp, grind =] theorem isStrictDualSlackFeasible_iff [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ}
    {y : m → ℝ} {s : n → ℝ} :
    IsStrictDualSlackFeasible A c y s ↔ Aᵀ *ᵥ y + s = c ∧ ∀ j, 0 < s j := Iff.rfl

/-- Dual equality constraint `Aᵀ *ᵥ y + s = c` for a strictly slack-feasible pair `(y, s)`. -/
theorem IsStrictDualSlackFeasible.eq_c [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ}
    {s : n → ℝ} (hd : IsStrictDualSlackFeasible A c y s) : Aᵀ *ᵥ y + s = c := hd.1

/-- Coordinatewise strict positivity `0 < s j` for a strictly slack-feasible pair `(y, s)`. -/
theorem IsStrictDualSlackFeasible.pos [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ}
    {s : n → ℝ} (hd : IsStrictDualSlackFeasible A c y s) (j : n) : 0 < s j := hd.2 j

/-- Strict dual slack feasibility implies dual slack feasibility. -/
theorem IsStrictDualSlackFeasible.to_isDualSlackFeasible [Fintype m] {A : Matrix m n ℝ}
    {c : n → ℝ} {y : m → ℝ} {s : n → ℝ} (hd : IsStrictDualSlackFeasible A c y s) :
    IsDualSlackFeasible A c y s := ⟨hd.eq_c, fun j ↦ (hd.pos j).le⟩

/-- Dual optimality in explicit slack form: `(y, s)` is dual slack feasible and maximizes `b ⬝ᵥ y`
over all dual slack feasible pairs `(y', s')`. -/
@[expose] def IsDualSlackOptimal [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (y : m → ℝ)
    (s : n → ℝ) : Prop :=
  IsDualSlackFeasible A c y s ∧ ∀ y' s', IsDualSlackFeasible A c y' s' → b ⬝ᵥ y' ≤ b ⬝ᵥ y

/-- Definitional unfolding of `IsDualSlackOptimal`. -/
theorem isDualSlackOptimal_def [Fintype m] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (y : m → ℝ) (s : n → ℝ) :
    IsDualSlackOptimal A b c y s =
      (IsDualSlackFeasible A c y s ∧
        ∀ y' s', IsDualSlackFeasible A c y' s' → b ⬝ᵥ y' ≤ b ⬝ᵥ y) := rfl

/-- Characterization of `IsDualSlackOptimal`. -/
@[simp, grind =] theorem isDualSlackOptimal_iff [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {y : m → ℝ} {s : n → ℝ} :
    IsDualSlackOptimal A b c y s ↔
      IsDualSlackFeasible A c y s ∧
        ∀ y' s', IsDualSlackFeasible A c y' s' → b ⬝ᵥ y' ≤ b ⬝ᵥ y := Iff.rfl

/-- Every dual slack optimal pair is dual slack feasible. -/
theorem IsDualSlackOptimal.isDualSlackFeasible [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {y : m → ℝ} {s : n → ℝ} (hd : IsDualSlackOptimal A b c y s) :
    IsDualSlackFeasible A c y s := hd.1

/-- A dual slack optimal pair `(y, s)` maximizes `b ⬝ᵥ y` over all dual slack feasible pairs. -/
theorem IsDualSlackOptimal.dotProduct_le [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {y y' : m → ℝ} {s s' : n → ℝ} (hd : IsDualSlackOptimal A b c y s)
    (hd' : IsDualSlackFeasible A c y' s') : b ⬝ᵥ y' ≤ b ⬝ᵥ y := hd.2 y' s' hd'

/-- Explicit-slack dual optimality `(y, s)` is equivalent to
`s = LinearProgramming.dualSlack A c y` together with `LinearProgramming.IsDualOptimal A b c y`. -/
theorem isDualSlackOptimal_iff_isDualOptimal [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {y : m → ℝ} {s : n → ℝ} :
    IsDualSlackOptimal A b c y s ↔
      s = LinearProgramming.dualSlack A c y ∧ LinearProgramming.IsDualOptimal A b c y := by
  rw [isDualSlackOptimal_iff, LinearProgramming.isDualOptimal_iff,
    isDualSlackFeasible_iff_isDualFeasible]
  refine ⟨fun ⟨⟨hs, hy⟩, hmax⟩ ↦ ⟨hs, hy, fun y' hy' ↦ ?_⟩,
    fun ⟨hs, hy, hmax⟩ ↦ ⟨⟨hs, hy⟩, fun y' s' hd' ↦ ?_⟩⟩
  · exact hmax y' (LinearProgramming.dualSlack A c y')
      (isDualSlackFeasible_iff_isDualFeasible.mpr ⟨rfl, hy'⟩)
  · exact hmax y' (isDualSlackFeasible_iff_isDualFeasible.mp hd').2

/-- Strong duality and complementary slackness for arbitrary primal optimal `xStar` and dual slack
optimal `(yStar, sStar)`: their objective values coincide, their inner product vanishes, and
`xStar j * sStar j = 0` for every coordinate `j`. -/
theorem optimal_compSlack_eq_zero [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ}
    (hx : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hd : IsDualSlackOptimal A b c yStar sStar) :
    c ⬝ᵥ xStar = b ⬝ᵥ yStar ∧ xStar ⬝ᵥ sStar = 0 ∧ ∀ j, xStar j * sStar j = 0 := by
  obtain ⟨hsStar, hyStar⟩ := isDualSlackOptimal_iff_isDualOptimal.mp hd
  obtain ⟨y0, hy0, hEq0⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hx
  have hle1 : c ⬝ᵥ xStar ≤ b ⬝ᵥ yStar :=
    hEq0.symm.trans_le (hyStar.dotProduct_le hy0.isDualFeasible)
  have hle2 : b ⬝ᵥ yStar ≤ c ⬝ᵥ xStar :=
    LinearProgramming.weak_duality hx.isPrimalFeasible hyStar.isDualFeasible
  have hObj : c ⬝ᵥ xStar = b ⬝ᵥ yStar := le_antisymm hle1 hle2
  have hcs0 :=
    (LinearProgramming.complementary_slackness_iff hx.isPrimalFeasible hyStar.isDualFeasible).mp
      hObj
  have hcs : ∀ j, xStar j * sStar j = 0 := fun j ↦ by
    rw [hsStar, mul_comm]
    exact hcs0 j
  have hdot : xStar ⬝ᵥ sStar = 0 := Finset.sum_eq_zero fun j _ ↦ hcs j
  exact ⟨hObj, hdot, hcs⟩

end DualSlackForm

/-! ### 2. Infinity-Norm Box Bound -/

section BoxBound

variable {m n : Type*}

/-- For any primal feasible `xStar`, dual slack feasible `(yStar, sStar)`, and nonnegative scalar
`ξ`, the joint supremum norm bound `‖(xStar, sStar)‖ ≤ ξ` holds if and only if
`0 ≤ xStar j ≤ ξ` and `0 ≤ sStar j ≤ ξ` for every `j`. -/
theorem norm_pair_le_iff_box [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hx : LinearProgramming.IsPrimalFeasible A b xStar)
    (hd : IsDualSlackFeasible A c yStar sStar) :
    ‖(xStar, sStar)‖ ≤ ξ ↔
      (∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ) ∧ ∀ j, 0 ≤ sStar j ∧ sStar j ≤ ξ := by
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hξ, pi_norm_le_iff_of_nonneg hξ]
  refine ⟨fun ⟨hxNorm, hsNorm⟩ ↦ ⟨fun j ↦ ⟨hx.nonneg j, ?_⟩, fun j ↦ ⟨hd.nonneg j, ?_⟩⟩,
    fun ⟨hxBox, hsBox⟩ ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · have hj := hxNorm j
    rwa [Real.norm_eq_abs, abs_of_nonneg (hx.nonneg j)] at hj
  · have hj := hsNorm j
    rwa [Real.norm_eq_abs, abs_of_nonneg (hd.nonneg j)] at hj
  · rw [Real.norm_eq_abs, abs_of_nonneg (hxBox j).1]
    exact (hxBox j).2
  · rw [Real.norm_eq_abs, abs_of_nonneg (hsBox j).1]
    exact (hsBox j).2

end BoxBound

/-! ### 3. `ε`-Optimal Solutions -/

section EpsSolution

variable {m n : Type*}

/-- Maximum of the complementarity inner product `x ⬝ᵥ s`, primal equality residual Euclidean norm
`vecNorm (b - A *ᵥ x)`, and dual equality residual Euclidean norm `vecNorm (c - Aᵀ *ᵥ y - s)`. -/
@[expose]
noncomputable def residualGapMax [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c x : n → ℝ) (y : m → ℝ) (s : n → ℝ) : ℝ :=
  max (x ⬝ᵥ s)
    (max (Optimization.InteriorPoint.vecNorm (b - A *ᵥ x))
      (Optimization.InteriorPoint.vecNorm (c - Aᵀ *ᵥ y - s)))

/-- Definitional unfolding of `residualGapMax`. -/
theorem residualGapMax_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c x : n → ℝ) (y : m → ℝ) (s : n → ℝ) :
    residualGapMax A b c x y s =
      max (x ⬝ᵥ s)
        (max (Optimization.InteriorPoint.vecNorm (b - A *ᵥ x))
          (Optimization.InteriorPoint.vecNorm (c - Aᵀ *ᵥ y - s))) := rfl

/-- Upper-bound characterization of `residualGapMax`. -/
@[simp] theorem residualGapMax_le_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {ε : ℝ} :
    residualGapMax A b c x y s ≤ ε ↔
      x ⬝ᵥ s ≤ ε ∧
        Optimization.InteriorPoint.vecNorm (b - A *ᵥ x) ≤ ε ∧
        Optimization.InteriorPoint.vecNorm (c - Aᵀ *ᵥ y - s) ≤ ε := by
  rw [residualGapMax_def, max_le_iff, max_le_iff]

/-- A primal–dual triple `(x, y, s)` is an `ε`-solution of the standard-form problem pair if
`x ≥ 0`, `s ≥ 0`, and `residualGapMax A b c x y s ≤ ε`. -/
@[expose] def IsEpsSolution [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ε : ℝ) (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ s j) ∧ residualGapMax A b c x y s ≤ ε

/-- Definitional unfolding of `IsEpsSolution`. -/
theorem isEpsSolution_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ε : ℝ) (x : n → ℝ) (y : m → ℝ) (s : n → ℝ) :
    IsEpsSolution A b c ε x y s =
      ((∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ s j) ∧ residualGapMax A b c x y s ≤ ε) := rfl

/-- Characterization of `IsEpsSolution`. -/
@[simp, grind =] theorem isEpsSolution_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ε : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} :
    IsEpsSolution A b c ε x y s ↔
      (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ s j) ∧ residualGapMax A b c x y s ≤ ε := Iff.rfl

/-- Primal coordinatewise nonnegativity of an `ε`-solution. -/
theorem IsEpsSolution.x_nonneg [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {ε : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : IsEpsSolution A b c ε x y s) (j : n) : 0 ≤ x j := h.1 j

/-- Dual slack coordinatewise nonnegativity of an `ε`-solution. -/
theorem IsEpsSolution.s_nonneg [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {ε : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : IsEpsSolution A b c ε x y s) (j : n) : 0 ≤ s j := h.2.1 j

/-- Residual and complementarity bound `residualGapMax A b c x y s ≤ ε` of an `ε`-solution. -/
theorem IsEpsSolution.residualGapMax_le [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {ε : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (h : IsEpsSolution A b c ε x y s) : residualGapMax A b c x y s ≤ ε := h.2.2

end EpsSolution

/-! ### 4. Initial Iterate, Residuals, and Perturbed Problems `(P_ν)` and `(D_ν)` -/

section PerturbedProblems

variable {m n : Type*}

/-- Initial primal iterate `x⁰ = ξ e` with all coordinates equal to `ξ`. -/
@[expose] def initX (ξ : ℝ) : n → ℝ := fun _ ↦ ξ

/-- Definitional unfolding of `initX`. -/
theorem initX_def (ξ : ℝ) : (initX ξ : n → ℝ) = fun _ ↦ ξ := rfl

/-- Coordinate evaluation of `initX`. -/
@[simp, grind =] theorem initX_apply (ξ : ℝ) (j : n) : initX ξ j = ξ := rfl

/-- `initX ξ` equals `ξ` scalar-multiplied by the all-ones vector `1`. -/
theorem initX_eq_smul_one (ξ : ℝ) : (initX ξ : n → ℝ) = ξ • 1 := by ext j; simp

/-- Initial dual multiplier iterate `y⁰ = 0`. -/
@[expose] def initY : m → ℝ := 0

/-- Definitional unfolding of `initY`. -/
theorem initY_def : (initY : m → ℝ) = 0 := rfl

/-- Coordinate evaluation of `initY`. -/
@[simp, grind =] theorem initY_apply (i : m) : (initY : m → ℝ) i = 0 := rfl

/-- Initial dual slack iterate `s⁰ = ξ e` with all coordinates equal to `ξ`. -/
@[expose] def initS (ξ : ℝ) : n → ℝ := fun _ ↦ ξ

/-- Definitional unfolding of `initS`. -/
theorem initS_def (ξ : ℝ) : (initS ξ : n → ℝ) = fun _ ↦ ξ := rfl

/-- Coordinate evaluation of `initS`. -/
@[simp, grind =] theorem initS_apply (ξ : ℝ) (j : n) : initS ξ j = ξ := rfl

/-- `initS ξ` equals `ξ` scalar-multiplied by the all-ones vector `1`. -/
theorem initS_eq_smul_one (ξ : ℝ) : (initS ξ : n → ℝ) = ξ • 1 := by ext j; simp

/-- Initial primal equality residual `r_b⁰ := b - A *ᵥ initX ξ`. -/
@[expose] def rB0 [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (ξ : ℝ) : m → ℝ := b - A *ᵥ initX ξ

/-- Definitional unfolding of `rB0`. -/
theorem rB0_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (ξ : ℝ) :
    rB0 A b ξ = b - A *ᵥ initX ξ := rfl

/-- Coordinate evaluation of `rB0`. -/
@[simp, grind =] theorem rB0_apply [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (ξ : ℝ) (i : m) :
    rB0 A b ξ i = b i - (A *ᵥ initX ξ) i := rfl

/-- Initial dual equality residual `r_c⁰ := c - initS ξ` (since `y⁰ = 0`). -/
@[expose] def rC0 (c : n → ℝ) (ξ : ℝ) : n → ℝ := c - initS ξ

/-- Definitional unfolding of `rC0`. -/
theorem rC0_def (c : n → ℝ) (ξ : ℝ) : rC0 c ξ = c - initS ξ := rfl

/-- Coordinate evaluation of `rC0`. -/
@[simp, grind =] theorem rC0_apply (c : n → ℝ) (ξ : ℝ) (j : n) : rC0 c ξ j = c j - ξ := rfl

/-- Perturbed primal right-hand side `b - ν • rB0 A b ξ` for problem `(P_ν)`. -/
@[expose]
def perturbedB [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (ξ ν : ℝ) : m → ℝ := b - ν • rB0 A b ξ

/-- Definitional unfolding of `perturbedB`. -/
theorem perturbedB_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (ξ ν : ℝ) :
    perturbedB A b ξ ν = b - ν • rB0 A b ξ := rfl

/-- Coordinate evaluation of `perturbedB`. -/
@[simp, grind =] theorem perturbedB_apply [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (ξ ν : ℝ)
    (i : m) :
    perturbedB A b ξ ν i = b i - ν * (b i - (A *ᵥ initX ξ) i) := rfl

/-- Equivalence between `A *ᵥ x = perturbedB A b ξ ν` and the residual form
`b - A *ᵥ x = ν • rB0 A b ξ`. -/
theorem mulVec_eq_perturbedB_iff [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    {ξ ν : ℝ} :
    A *ᵥ x = perturbedB A b ξ ν ↔ b - A *ᵥ x = ν • rB0 A b ξ := by
  rw [perturbedB_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext i <;> have hi := congrFun h i <;>
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢ <;> linarith

/-- Perturbed dual right-hand side (and perturbed primal cost) `c - ν • rC0 c ξ` for `(P_ν)` and
`(D_ν)`. -/
@[expose] def perturbedC (c : n → ℝ) (ξ ν : ℝ) : n → ℝ :=
  c - ν • rC0 c ξ

/-- Definitional unfolding of `perturbedC`. -/
theorem perturbedC_def (c : n → ℝ) (ξ ν : ℝ) :
    perturbedC c ξ ν = c - ν • rC0 c ξ := rfl

/-- Coordinate evaluation of `perturbedC`. -/
@[simp, grind =] theorem perturbedC_apply (c : n → ℝ) (ξ ν : ℝ) (j : n) :
    perturbedC c ξ ν j = c j - ν * (c j - ξ) := rfl

/-- Equivalence between `Aᵀ *ᵥ y + s = perturbedC c ξ ν` and the residual form
`c - Aᵀ *ᵥ y - s = ν • rC0 c ξ`. -/
theorem dual_eq_perturbedC_iff [Fintype m] {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ}
    {s : n → ℝ} {ξ ν : ℝ} :
    Aᵀ *ᵥ y + s = perturbedC c ξ ν ↔ c - Aᵀ *ᵥ y - s = ν • rC0 c ξ := by
  rw [perturbedC_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext j <;> have hj := congrFun h j <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢ <;> linarith

/-- The interior-point condition (IPC) for a standard-form problem pair `(A, b, c)`: existence of
a strictly primal feasible vector `x > 0` and a strictly dual slack feasible pair `(y, s)` with
`s > 0`. -/
@[expose]
def SatisfiesIPC [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) : Prop :=
  (∃ x, LinearProgramming.IsStrictPrimalFeasible A b x) ∧
    ∃ y s, IsStrictDualSlackFeasible A c y s

/-- Definitional unfolding of `SatisfiesIPC`. -/
theorem satisfiesIPC_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    SatisfiesIPC A b c =
      ((∃ x, LinearProgramming.IsStrictPrimalFeasible A b x) ∧
        ∃ y s, IsStrictDualSlackFeasible A c y s) := rfl

/-- Characterization of `SatisfiesIPC`. -/
@[simp, grind =] theorem satisfiesIPC_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} :
    SatisfiesIPC A b c ↔
      (∃ x, LinearProgramming.IsStrictPrimalFeasible A b x) ∧
        ∃ y s, IsStrictDualSlackFeasible A c y s := Iff.rfl

/-- At `ν = 1` and for `0 < ξ`, `initX ξ` is strictly primal feasible for the perturbed primal
problem `(P_1)`. -/
theorem isStrictPrimalFeasible_initX_perturbed_one [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    LinearProgramming.IsStrictPrimalFeasible A (perturbedB A b ξ 1) (initX ξ) := by
  rw [LinearProgramming.isStrictPrimalFeasible_iff, mulVec_eq_perturbedB_iff, one_smul, rB0_def]
  exact ⟨rfl, fun _ ↦ hξ⟩

/-- At `ν = 1` and for `0 < ξ`, `(initY, initS ξ)` is strictly dual slack feasible for the
perturbed dual problem `(D_1)`. -/
theorem isStrictDualSlackFeasible_init_perturbed_one [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    IsStrictDualSlackFeasible A (perturbedC c ξ 1) initY (initS ξ) := by
  rw [isStrictDualSlackFeasible_iff, dual_eq_perturbedC_iff, initY_def, Matrix.mulVec_zero,
    sub_zero, one_smul, rC0_def]
  exact ⟨rfl, fun _ ↦ hξ⟩

/-- At `ν = 1` and for `0 < ξ`, the perturbed problem pair `(P_1)` and `(D_1)` satisfies the
interior-point condition. -/
theorem satisfiesIPC_perturbed_one [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {ξ : ℝ} (hξ : 0 < ξ) :
    SatisfiesIPC A (perturbedB A b ξ 1) (perturbedC c ξ 1) :=
  ⟨⟨initX ξ, isStrictPrimalFeasible_initX_perturbed_one A b hξ⟩,
    ⟨initY, initS ξ, isStrictDualSlackFeasible_init_perturbed_one A c hξ⟩⟩

end PerturbedProblems

/-! ### 5. Feasibility Equivalence with Perturbed Interior-Point Condition -/

section PerturbedIPC

variable {m n : Type*}

private lemma max_zero_sub_max_neg_zero (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr), sub_zero]
  · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), zero_sub, neg_neg]

/-- The original standard-form problems `(P)` and `(D)` are both feasible if and only if for every
`ν ∈ (0, 1]` the perturbed problems `(P_ν)` and `(D_ν)` satisfy the interior-point condition. -/
theorem feasible_iff_forall_perturbed_satisfiesIPC [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ξ : ℝ} (hξ : 0 < ξ) :
    ((∃ x, LinearProgramming.IsPrimalFeasible A b x) ∧ ∃ y s, IsDualSlackFeasible A c y s) ↔
      ∀ ν, 0 < ν → ν ≤ 1 → SatisfiesIPC A (perturbedB A b ξ ν) (perturbedC c ξ ν) := by
  refine ⟨fun ⟨⟨xBar, hxBar⟩, ⟨yBar, sBar, hdBar⟩⟩ ν hν0 hν1 ↦ ?_, fun hIPC ↦ ?_⟩
  · have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν1
    have hνξ : 0 < ν * ξ := mul_pos hν0 hξ
    refine ⟨⟨(1 - ν) • xBar + ν • initX ξ, ?_⟩,
      ⟨(1 - ν) • yBar, (1 - ν) • sBar + ν • initS ξ, ?_⟩⟩
    · rw [LinearProgramming.isStrictPrimalFeasible_iff]
      refine ⟨?_, fun j ↦ ?_⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxBar.mulVec_eq, Matrix.mulVec_smul]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, perturbedB_apply]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, initX_apply]
        exact add_pos_of_nonneg_of_pos (mul_nonneg h1ν (hxBar.nonneg j)) hνξ
    · rw [isStrictDualSlackFeasible_iff]
      refine ⟨?_, fun j ↦ ?_⟩
      · have hlin :
            Aᵀ *ᵥ ((1 - ν) • yBar) + ((1 - ν) • sBar + ν • initS ξ) =
              (1 - ν) • (Aᵀ *ᵥ yBar + sBar) + ν • initS ξ := by
          rw [Matrix.mulVec_smul, smul_add, add_assoc]
        rw [hlin, hdBar.eq_c]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, initS_apply, perturbedC_apply]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, initS_apply]
        exact add_pos_of_nonneg_of_pos (mul_nonneg h1ν (hdBar.nonneg j)) hνξ
  · let νSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hνPos : ∀ k : ℕ, 0 < νSeq k := fun k ↦ by dsimp [νSeq]; positivity
    have hνLe : ∀ k : ℕ, νSeq k ≤ 1 := fun k ↦ by
      dsimp [νSeq]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hTendstoν : Filter.Tendsto νSeq Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨?_, ?_⟩
    · have hClosedP : IsClosed (A.mulVecLin '' {x : n → ℝ | ∀ j, 0 ≤ x j}) :=
        LinearMap.isClosed_image_nonneg A.mulVecLin
      have hMemP : ∀ k : ℕ, perturbedB A b ξ (νSeq k) ∈
          A.mulVecLin '' {x : n → ℝ | ∀ j, 0 ≤ x j} := fun k ↦ by
        obtain ⟨x, hx⟩ := (hIPC (νSeq k) (hνPos k) (hνLe k)).1
        exact ⟨x, fun j ↦ (hx.pos j).le, hx.mulVec_eq⟩
      have hLimP : Filter.Tendsto (fun k : ℕ ↦ perturbedB A b ξ (νSeq k))
          Filter.atTop (nhds b) := by
        simpa only [perturbedB_def, zero_smul, sub_zero] using
          tendsto_const_nhds.sub (hTendstoν.smul_const (rB0 A b ξ))
      obtain ⟨x, hx0, hAx⟩ := hClosedP.mem_of_tendsto hLimP (Filter.Eventually.of_forall hMemP)
      exact ⟨x, LinearProgramming.isPrimalFeasible_iff.mpr ⟨hAx, hx0⟩⟩
    · let LD : (((m ⊕ m) ⊕ n) → ℝ) →ₗ[ℝ] (n → ℝ) :=
        { toFun := fun u ↦
            Aᵀ *ᵥ (fun i ↦ u (.inl (.inl i)) - u (.inl (.inr i))) + fun j ↦ u (.inr j)
          map_add' := fun u v ↦ by
            have hsub : (fun i ↦ (u + v) (.inl (.inl i)) - (u + v) (.inl (.inr i))) =
                (fun i ↦ u (.inl (.inl i)) - u (.inl (.inr i))) +
                  fun i ↦ v (.inl (.inl i)) - v (.inl (.inr i)) := by ext i; simp; ring
            rw [hsub, Matrix.mulVec_add]; ext j; simp; ring
          map_smul' := fun r u ↦ by
            have hsub : (fun i ↦ (r • u) (.inl (.inl i)) - (r • u) (.inl (.inr i))) =
                r • fun i ↦ u (.inl (.inl i)) - u (.inl (.inr i)) := by ext i; simp [mul_sub]
            rw [hsub, Matrix.mulVec_smul]; ext j; simp [mul_add] }
      have hClosedD : IsClosed (LD '' {u : ((m ⊕ m) ⊕ n) → ℝ | ∀ idx, 0 ≤ u idx}) :=
        LinearMap.isClosed_image_nonneg LD
      have hMemD : ∀ k : ℕ, perturbedC c ξ (νSeq k) ∈
          LD '' {u : ((m ⊕ m) ⊕ n) → ℝ | ∀ idx, 0 ≤ u idx} := fun k ↦ by
        obtain ⟨y, s, hd⟩ := (hIPC (νSeq k) (hνPos k) (hνLe k)).2
        let u : ((m ⊕ m) ⊕ n) → ℝ :=
          Sum.elim (Sum.elim (fun i ↦ max (y i) 0) (fun i ↦ max (-y i) 0)) s
        refine ⟨u, ?_, ?_⟩
        · rintro ((i | i) | j)
          · exact le_max_right (y i) 0
          · exact le_max_right (-y i) 0
          · exact (hd.pos j).le
        · change Aᵀ *ᵥ (fun i ↦ max (y i) 0 - max (-y i) 0) + s = perturbedC c ξ (νSeq k)
          rw [funext fun i ↦ max_zero_sub_max_neg_zero (y i), hd.eq_c]
      have hLimD : Filter.Tendsto (fun k : ℕ ↦ perturbedC c ξ (νSeq k))
          Filter.atTop (nhds c) := by
        simpa only [perturbedC_def, zero_smul, sub_zero] using
          tendsto_const_nhds.sub (hTendstoν.smul_const (rC0 c ξ))
      obtain ⟨u, hu0, hLu⟩ := hClosedD.mem_of_tendsto hLimD (Filter.Eventually.of_forall hMemD)
      exact ⟨fun i ↦ u (.inl (.inl i)) - u (.inl (.inr i)), fun j ↦ u (.inr j),
        isDualSlackFeasible_iff.mpr ⟨hLu, fun j ↦ hu0 (.inr j)⟩⟩

end PerturbedIPC

/-! ### 6. Central Path Existence and Uniqueness -/

section CentralPathExistence

variable {m n : Type*}

private lemma barrier_term_lower_bound {s μ t : ℝ} (hs : 0 < s) (hμ : 0 < μ) (ht : 0 < t) :
    μ - μ * Real.log (μ / s) ≤ s * t - μ * Real.log t := by
  have hu : 0 < s * t / μ := div_pos (mul_pos hs ht) hμ
  have hlog_le : Real.log (s * t / μ) ≤ s * t / μ - 1 := Real.log_le_sub_one_of_pos hu
  have hprod : (s * t / μ) * (μ / s) = t := by
    have hsne : s ≠ 0 := hs.ne'; have hμne : μ ≠ 0 := hμ.ne'; field_simp
  have hlog_add : μ * Real.log (s * t / μ) + μ * Real.log (μ / s) = μ * Real.log t := by
    rw [← mul_add, ← Real.log_mul hu.ne' (div_pos hμ hs).ne', hprod]
  have hmul : μ * Real.log (s * t / μ) ≤ μ * (s * t / μ - 1) :=
    mul_le_mul_of_nonneg_left hlog_le hμ.le
  have hsimp : μ * (s * t / μ - 1) = s * t - μ := by
    have hμne : μ ≠ 0 := hμ.ne'; field_simp
  linarith

private lemma barrier_term_pos_lower {s μ t U : ℝ} (hs : 0 < s) (hμ : 0 < μ) (ht : 0 < t)
    (hU : s * t - μ * Real.log t ≤ U) : Real.exp (-U / μ) ≤ t := by
  have hst : 0 < s * t := mul_pos hs ht
  have hlog : -U / μ ≤ Real.log t := by rw [div_le_iff₀ hμ]; linarith
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log ht)

private lemma barrier_term_upper {s μ t U : ℝ} (hs : 0 < s) (hμ : 0 < μ) (ht : 0 < t)
    (hU : s * t - μ * Real.log t ≤ U) :
    t ≤ 2 * (U - μ + μ * Real.log (2 * μ / s)) / s := by
  have hu : 0 < s * t / (2 * μ) := div_pos (mul_pos hs ht) (by positivity)
  have hlog_le : Real.log (s * t / (2 * μ)) ≤ s * t / (2 * μ) - 1 :=
    Real.log_le_sub_one_of_pos hu
  have hprod : (s * t / (2 * μ)) * (2 * μ / s) = t := by
    have hsne : s ≠ 0 := hs.ne'; have hμne : μ ≠ 0 := hμ.ne'; field_simp
  have hlog_add :
      μ * Real.log (s * t / (2 * μ)) + μ * Real.log (2 * μ / s) = μ * Real.log t := by
    rw [← mul_add, ← Real.log_mul hu.ne' (div_pos (by positivity) hs).ne', hprod]
  have hmul : μ * Real.log (s * t / (2 * μ)) ≤ μ * (s * t / (2 * μ) - 1) :=
    mul_le_mul_of_nonneg_left hlog_le hμ.le
  have hsimp : μ * (s * t / (2 * μ) - 1) = s * t / 2 - μ := by
    have hμne : μ ≠ 0 := hμ.ne'; field_simp
  rw [le_div_iff₀ hs]
  linarith

private lemma neg_log_one_add_le {r : ℝ} (hr : 1 / 2 ≤ 1 + r) :
    -Real.log (1 + r) ≤ -r + 2 * r ^ 2 := by
  have h1r : 0 < 1 + r := by linarith
  have hinv_le : Real.log (1 + r)⁻¹ ≤ (1 + r)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1r)
  rw [Real.log_inv] at hinv_le
  have hfrac : (1 + r)⁻¹ - 1 = -r + r ^ 2 / (1 + r) := by
    have hne : 1 + r ≠ 0 := h1r.ne'; field_simp; ring
  have hquad : r ^ 2 / (1 + r) ≤ 2 * r ^ 2 := by
    rw [div_le_iff₀ h1r]; nlinarith [sq_nonneg r]
  linarith

private lemma barrier_minimizer_stationarity [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c xStar : n → ℝ} {μ : ℝ} (hμ : 0 < μ) (hxEq : A *ᵥ xStar = b) (hxPos : ∀ j, 0 < xStar j)
    (hmin : ∀ x : n → ℝ, A *ᵥ x = b → (∀ j, 0 < x j) →
      c ⬝ᵥ xStar - μ * ∑ j, Real.log (xStar j) ≤ c ⬝ᵥ x - μ * ∑ j, Real.log (x j))
    (d : n → ℝ) (hd : A *ᵥ d = 0) :
    (c - fun j ↦ μ / xStar j) ⬝ᵥ d = 0 := by
  suffices hnonneg : ∀ v : n → ℝ, A *ᵥ v = 0 → 0 ≤ (c - fun j ↦ μ / xStar j) ⬝ᵥ v by
    have h1 := hnonneg d hd
    have h2 := hnonneg (-d) (by rw [Matrix.mulVec_neg, hd, neg_zero])
    rw [dotProduct_neg] at h2
    linarith
  intro v hv
  let M : ℝ := (∑ j : n, |v j / xStar j|) + 1
  have hMpos : 0 < M := by
    have hsum : 0 ≤ ∑ j : n, |v j / xStar j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let t0 : ℝ := 1 / (2 * M)
  have ht0pos : 0 < t0 := div_pos one_pos (by positivity)
  let Q : ℝ := 2 * μ * ∑ j : n, (v j / xStar j) ^ 2
  have hQnonneg : 0 ≤ Q :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hIneq : ∀ t : ℝ, 0 < t → t ≤ t0 →
      0 ≤ (c - fun j ↦ μ / xStar j) ⬝ᵥ v + Q * t := by
    intro t ht0 htLe
    have hr_abs : ∀ j : n, |t * (v j / xStar j)| ≤ 1 / 2 := fun j ↦ by
      have hj_le : |v j / xStar j| ≤ M := by
        have hsingle : |v j / xStar j| ≤ ∑ k : n, |v k / xStar k| :=
          Finset.single_le_sum (f := fun k ↦ |v k / xStar k|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
        linarith
      rw [abs_mul, abs_of_pos ht0]
      calc t * |v j / xStar j|
          ≤ t0 * M := mul_le_mul htLe hj_le (abs_nonneg _) ht0pos.le
        _ = 1 / 2 := by dsimp [t0]; have hMne : M ≠ 0 := hMpos.ne'; field_simp
    have h1r : ∀ j : n, 1 / 2 ≤ 1 + t * (v j / xStar j) := fun j ↦ by
      linarith [neg_abs_le (t * (v j / xStar j)), hr_abs j]
    let xt : n → ℝ := xStar + t • v
    have hxtEq : A *ᵥ xt = b := by
      dsimp [xt]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxEq, hv, smul_zero, add_zero]
    have hxtFac : ∀ j : n, xt j = xStar j * (1 + t * (v j / xStar j)) := fun j ↦ by
      dsimp [xt]; have hxne : xStar j ≠ 0 := (hxPos j).ne'; field_simp
    have hxtPos : ∀ j : n, 0 < xt j := fun j ↦ by
      rw [hxtFac j]; exact mul_pos (hxPos j) (by linarith [h1r j])
    have hopt := hmin xt hxtEq hxtPos
    have hlog_diff : ∀ j : n,
        -(Real.log (xt j) - Real.log (xStar j)) ≤
          -(t * (v j / xStar j)) + 2 * (t * (v j / xStar j)) ^ 2 := fun j ↦ by
      have hpos1 : 0 < 1 + t * (v j / xStar j) := by linarith [h1r j]
      have heq : -(Real.log (xt j) - Real.log (xStar j)) =
          -Real.log (1 + t * (v j / xStar j)) := by
        rw [hxtFac j, Real.log_mul (hxPos j).ne' hpos1.ne']; ring
      rw [heq]
      exact neg_log_one_add_le (h1r j)
    have hsum_log :
        μ * ∑ j : n, -(Real.log (xt j) - Real.log (xStar j)) ≤
          -t * (∑ j : n, (μ / xStar j) * v j) + Q * t ^ 2 := by
      have hstep :
          ∑ j : n, -(Real.log (xt j) - Real.log (xStar j)) ≤
            ∑ j : n, (-(t * (v j / xStar j)) + 2 * (t * (v j / xStar j)) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hlog_diff j
      have hmul := mul_le_mul_of_nonneg_left hstep hμ.le
      have hs1 : -t * (∑ j : n, (μ / xStar j) * v j) =
          ∑ j : n, -t * ((μ / xStar j) * v j) := Finset.mul_sum _ _ _
      have hs2 : Q * t ^ 2 = ∑ j : n, 2 * μ * (v j / xStar j) ^ 2 * t ^ 2 := by
        dsimp [Q]; rw [Finset.mul_sum, Finset.sum_mul]
      have hrhs :
          μ * ∑ j : n, (-(t * (v j / xStar j)) + 2 * (t * (v j / xStar j)) ^ 2) =
            -t * (∑ j : n, (μ / xStar j) * v j) + Q * t ^ 2 := by
        rw [Finset.mul_sum, hs1, hs2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      exact hmul.trans_eq hrhs
    have hdiff_nonneg :
        0 ≤ t * (c ⬝ᵥ v) + μ * ∑ j : n, -(Real.log (xt j) - Real.log (xStar j)) := by
      have hc_diff : c ⬝ᵥ xt - c ⬝ᵥ xStar = t * (c ⬝ᵥ v) := by
        dsimp [xt]; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      have hl_diff :
          -(μ * ∑ j : n, Real.log (xt j)) + μ * ∑ j : n, Real.log (xStar j) =
            μ * ∑ j : n, -(Real.log (xt j) - Real.log (xStar j)) := by
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hquad_ineq : 0 ≤ t * ((c - fun j ↦ μ / xStar j) ⬝ᵥ v + Q * t) := by
      have hdot_sub :
          (c - fun j ↦ μ / xStar j) ⬝ᵥ v = c ⬝ᵥ v - ∑ j : n, (μ / xStar j) * v j := by
        rw [sub_dotProduct]; rfl
      rw [hdot_sub]; linarith
    exact nonneg_of_mul_nonneg_right hquad_ineq ht0
  by_contra hlt
  push Not at hlt
  let g : ℝ := (c - fun j ↦ μ / xStar j) ⬝ᵥ v
  have hg : g < 0 := hlt
  let tTest : ℝ := min t0 (-g / (2 * (Q + 1)))
  have htTest_pos : 0 < tTest := lt_min ht0pos (div_pos (neg_pos.mpr hg) (by positivity))
  have hQt : Q * tTest ≤ -g / 2 := by
    have h1 : (Q + 1) * tTest ≤ (Q + 1) * (-g / (2 * (Q + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have h2 : (Q + 1) * (-g / (2 * (Q + 1))) = -g / 2 := by
      have hne : Q + 1 ≠ 0 := by positivity
      field_simp
    nlinarith [htTest_pos]
  have h0 := hIneq tTest htTest_pos (min_le_left _ _)
  change 0 ≤ g + Q * tTest at h0
  linarith

/-- Under full row rank of `A`, the interior-point condition `SatisfiesIPC A b c`, and `0 < μ`,
there exists a unique central-path triple `(x, y, s)` satisfying
`LinearProgramming.IsCentralPathPoint A b c μ x y s`. -/
theorem existsUnique_isCentralPathPoint [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {μ : ℝ} (hA : A.HasFullRowRank) (hipc : SatisfiesIPC A b c)
    (hμ : 0 < μ) :
    ∃! sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
      LinearProgramming.IsCentralPathPoint A b c μ sol.1 sol.2.1 sol.2.2 := by
  classical
  obtain ⟨⟨x0, hx0⟩, ⟨y0, s0, hd0⟩⟩ := hipc
  let f : (n → ℝ) → ℝ := fun x ↦ c ⬝ᵥ x - μ * ∑ j : n, Real.log (x j)
  let g : n → ℝ → ℝ := fun j t ↦ s0 j * t - μ * Real.log t
  have hf_decomp : ∀ x : n → ℝ, A *ᵥ x = b → f x = y0 ⬝ᵥ b + ∑ j : n, g j (x j) := by
    intro x hAx
    have hcEq : c = Aᵀ *ᵥ y0 + s0 := hd0.eq_c.symm
    have hAy : (Aᵀ *ᵥ y0) ⬝ᵥ x = y0 ⬝ᵥ b := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hAx]
    have hcx : c ⬝ᵥ x = y0 ⬝ᵥ b + ∑ j : n, s0 j * x j := by
      rw [hcEq, add_dotProduct, hAy]; rfl
    dsimp [f, g]
    rw [hcx, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  let mLow : n → ℝ := fun j ↦ μ - μ * Real.log (μ / s0 j)
  have hmLow : ∀ (j : n) {t : ℝ}, 0 < t → mLow j ≤ g j t :=
    fun j {_} ht ↦ barrier_term_lower_bound (hd0.pos j) hμ ht
  let Δ : ℝ := ∑ j : n, (g j (x0 j) - mLow j)
  let U : n → ℝ := fun k ↦ mLow k + Δ
  let δ : n → ℝ := fun k ↦ Real.exp (-U k / μ)
  let B : n → ℝ := fun k ↦ 2 * (U k - μ + μ * Real.log (2 * μ / s0 k)) / s0 k
  have hSublevel : ∀ x : n → ℝ, A *ᵥ x = b → (∀ j, 0 < x j) → f x ≤ f x0 →
      ∀ k : n, δ k ≤ x k ∧ x k ≤ B k := by
    intro x hAx hxPos hfx k
    have hsum_le : ∑ j : n, g j (x j) ≤ ∑ j : n, g j (x0 j) := by
      linarith [hf_decomp x hAx, hf_decomp x0 hx0.mulVec_eq]
    have hgk_sub : g k (x k) - mLow k ≤ Δ := by
      calc g k (x k) - mLow k
          ≤ ∑ j : n, (g j (x j) - mLow j) :=
            Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hmLow j (hxPos j)))
              (Finset.mem_univ k)
        _ = (∑ j : n, g j (x j)) - ∑ j : n, mLow j := Finset.sum_sub_distrib _ _
        _ ≤ (∑ j : n, g j (x0 j)) - ∑ j : n, mLow j := sub_le_sub_right hsum_le _
        _ = Δ := (Finset.sum_sub_distrib _ _).symm
    have hgk_le : g k (x k) ≤ U k := by dsimp [U]; linarith
    exact ⟨barrier_term_pos_lower (hd0.pos k) hμ (hxPos k) hgk_le,
      barrier_term_upper (hd0.pos k) hμ (hxPos k) hgk_le⟩
  let K : Set (n → ℝ) :=
    (Set.pi Set.univ fun k ↦ Set.Icc (δ k) (B k)) ∩ {x : n → ℝ | A *ᵥ x = b}
  have hClosedAff : IsClosed {x : n → ℝ | A *ᵥ x = b} :=
    isClosed_singleton.preimage (by fun_prop : Continuous fun x : n → ℝ ↦ A *ᵥ x)
  have hCompactK : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right hClosedAff
  have hx0MemK : x0 ∈ K :=
    ⟨fun k _ ↦ hSublevel x0 hx0.mulVec_eq hx0.pos le_rfl k, hx0.mulVec_eq⟩
  have hContF : ContinuousOn f K := by
    have hContLin : ContinuousOn (fun x : n → ℝ ↦ c ⬝ᵥ x) K :=
      (by fun_prop : Continuous fun x : n → ℝ ↦ ∑ j : n, c j * x j).continuousOn
    have hContSumLog : ∀ s : Finset n,
        ContinuousOn (fun x : n → ℝ ↦ ∑ j ∈ s, Real.log (x j)) K := fun s ↦ by
      induction s using Finset.induction with
      | empty => simpa using continuousOn_const
      | insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact ((continuous_apply j).continuousOn.log fun x hx ↦
          (lt_of_lt_of_le (Real.exp_pos _) (hx.1 j trivial).1).ne').add ih
    exact hContLin.sub (continuousOn_const.mul (hContSumLog Finset.univ))
  obtain ⟨xStar, hxStarK, hxStarMin⟩ := hCompactK.exists_isMinOn ⟨x0, hx0MemK⟩ hContF
  have hxStarEq : A *ᵥ xStar = b := hxStarK.2
  have hxStarPos : ∀ j : n, 0 < xStar j := fun j ↦
    lt_of_lt_of_le (Real.exp_pos _) (hxStarK.1 j trivial).1
  have hxStarGlobal : ∀ x : n → ℝ, A *ᵥ x = b → (∀ j, 0 < x j) → f xStar ≤ f x := by
    intro x hAx hxPos
    rcases le_or_gt (f x) (f x0) with hle | hgt
    · exact hxStarMin ⟨fun k _ ↦ hSublevel x hAx hxPos hle k, hAx⟩
    · exact (hxStarMin hx0MemK).trans hgt.le
  let sStar : n → ℝ := fun j ↦ μ / xStar j
  have hsStarPos : ∀ j : n, 0 < sStar j := fun j ↦ div_pos hμ (hxStarPos j)
  have hComp : ∀ j : n, xStar j * sStar j = μ := fun j ↦
    mul_div_cancel₀ μ (hxStarPos j).ne'
  have hOrth : ∀ d : n → ℝ, A *ᵥ d = 0 → (c - sStar) ⬝ᵥ d = 0 :=
    barrier_minimizer_stationarity hμ hxStarEq hxStarPos hxStarGlobal
  obtain ⟨u, hu⟩ := hA.posDef_mul_transpose.isUnit
  let yStar : m → ℝ := (↑u⁻¹ : Matrix m m ℝ) *ᵥ (A *ᵥ (c - sStar))
  let res : n → ℝ := (c - sStar) - Aᵀ *ᵥ yStar
  have hAres : A *ᵥ res = 0 := by
    dsimp [res, yStar]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← hu, Matrix.mulVec_mulVec,
      Units.mul_inv, Matrix.one_mulVec, sub_self]
  have hres_dot : res ⬝ᵥ res = 0 := by
    have h1 : (c - sStar) ⬝ᵥ res = 0 := hOrth res hAres
    have h2 : (Aᵀ *ᵥ yStar) ⬝ᵥ res = 0 := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hAres, dotProduct_zero]
    dsimp [res]; rw [sub_dotProduct, h1, h2, sub_zero]
  have hDualEq : Aᵀ *ᵥ yStar + sStar = c := by
    rw [← sub_eq_zero.mp (dotProduct_self_eq_zero.mp hres_dot), sub_add_cancel]
  have hSolCP : LinearProgramming.IsCentralPathPoint A b c μ xStar yStar sStar :=
    LinearProgramming.isCentralPathPoint_iff.mpr
      ⟨hxStarEq, hDualEq, hxStarPos, hsStarPos, hComp⟩
  refine ⟨(xStar, yStar, sStar), hSolCP, ?_⟩
  rintro ⟨x', y', s'⟩ hCP'
  have hAdiff : A *ᵥ (x' - xStar) = 0 := by
    rw [Matrix.mulVec_sub, hCP'.primal_eq, hxStarEq, sub_self]
  have hSdiff : s' - sStar = -(Aᵀ *ᵥ (y' - yStar)) := by
    ext j
    have hj1 := congrFun hCP'.dual_eq j
    have hj2 := congrFun hDualEq j
    have hj3 : (Aᵀ *ᵥ (y' - yStar)) j = (Aᵀ *ᵥ y') j - (Aᵀ *ᵥ yStar) j := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    simp only [Pi.sub_apply, Pi.neg_apply, hj3]
    simp only [Pi.add_apply] at hj1 hj2
    linarith
  have hDotZero : (x' - xStar) ⬝ᵥ (s' - sStar) = 0 := by
    rw [hSdiff, dotProduct_neg, dotProduct_comm, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, hAdiff, dotProduct_zero, neg_zero]
  have hTermFormula : ∀ j : n,
      -((x' j - xStar j) * (s' j - sStar j)) =
        μ * (x' j - xStar j) ^ 2 / (x' j * xStar j) := fun j ↦ by
    have hs'Eq : s' j = μ / x' j :=
      eq_div_of_mul_eq (hCP'.primal_pos j).ne' ((mul_comm _ _).trans (hCP'.compSlack j))
    have hsStarEq : sStar j = μ / xStar j := rfl
    rw [hs'Eq, hsStarEq]
    have hx1 : x' j ≠ 0 := (hCP'.primal_pos j).ne'
    have hx2 : xStar j ≠ 0 := (hxStarPos j).ne'
    field_simp; ring
  have hTermNonneg : ∀ j : n, 0 ≤ -((x' j - xStar j) * (s' j - sStar j)) := fun j ↦ by
    rw [hTermFormula j]
    exact div_nonneg (mul_nonneg hμ.le (sq_nonneg _))
      (mul_pos (hCP'.primal_pos j) (hxStarPos j)).le
  have hSumNegZero : ∑ j : n, -((x' j - xStar j) * (s' j - sStar j)) = 0 := by
    rw [Finset.sum_neg_distrib]; exact neg_eq_zero.mpr hDotZero
  have hTermZero : ∀ j : n, -((x' j - xStar j) * (s' j - sStar j)) = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hTermNonneg k).mp hSumNegZero j
      (Finset.mem_univ j)
  have hxEq' : x' = xStar := funext fun j ↦ by
    have hj := hTermZero j
    rw [hTermFormula j, div_eq_zero_iff] at hj
    rcases hj with hnum | hden
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum).resolve_left hμ.ne'))
    · exact False.elim ((mul_pos (hCP'.primal_pos j) (hxStarPos j)).ne' hden)
  have hsEq' : s' = sStar := funext fun j ↦ by
    have h1 := hCP'.compSlack j
    rw [hxEq'] at h1
    exact mul_left_cancel₀ (hxStarPos j).ne' (h1.trans (hComp j).symm)
  have hyEq' : y' = yStar := by
    apply hA.transpose_mulVec_injective
    have h1 := hCP'.dual_eq
    rw [hsEq', ← hDualEq] at h1
    exact add_right_cancel h1
  exact Prod.ext hxEq' (Prod.ext hyEq' hsEq')

/-- Existence and uniqueness of the perturbed central-path point `(x(μ, ν), y(μ, ν), s(μ, ν))`
for every `0 < ξ`, `ν ∈ (0, 1]`, and `0 < μ` whenever `A` has full row rank and the original
problems `(P)` and `(D)` are feasible. -/
theorem existsUnique_perturbed_centralPath [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ξ μ ν : ℝ} (hA : A.HasFullRowRank)
    (hP : ∃ x, LinearProgramming.IsPrimalFeasible A b x)
    (hD : ∃ y s, IsDualSlackFeasible A c y s) (hξ : 0 < ξ) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hμ : 0 < μ) :
    ∃! sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
      LinearProgramming.IsCentralPathPoint A (perturbedB A b ξ ν) (perturbedC c ξ ν) μ
        sol.1 sol.2.1 sol.2.2 :=
  existsUnique_isCentralPathPoint hA
    ((feasible_iff_forall_perturbed_satisfiesIPC hξ).mp ⟨hP, hD⟩ ν hν0 hν1) hμ

/-- For `0 < μ`, `LinearProgramming.IsCentralPathPoint A b c μ x y s` is equivalent to the
nonnegative-orthant central-path system `A *ᵥ x = b`, `Aᵀ *ᵥ y + s = c`, `0 ≤ x`, `0 ≤ s`, and
`x * s = μ e` (Equation `(2)`). -/
theorem isCentralPathPoint_iff_nonneg [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {μ : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} (hμ : 0 < μ) :
    LinearProgramming.IsCentralPathPoint A b c μ x y s ↔
      A *ᵥ x = b ∧ Aᵀ *ᵥ y + s = c ∧ (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ s j) ∧
        ∀ j, x j * s j = μ := by
  rw [LinearProgramming.isCentralPathPoint_iff]
  refine ⟨fun ⟨hp, hd, hx, hs, hcs⟩ ↦ ⟨hp, hd, fun j ↦ (hx j).le, fun j ↦ (hs j).le, hcs⟩,
    fun ⟨hp, hd, hx, hs, hcs⟩ ↦ ⟨hp, hd,
      fun j ↦ lt_of_le_of_ne (hx j) fun h0 ↦ by
        have h := hcs j; rw [← h0, zero_mul] at h; exact hμ.ne' h.symm,
      fun j ↦ lt_of_le_of_ne (hs j) fun h0 ↦ by
        have h := hcs j; rw [← h0, mul_zero] at h; exact hμ.ne' h.symm,
      hcs⟩⟩

/-- Existence and uniqueness of the perturbed central-path point `(x(μ, ν), y(μ, ν), s(μ, ν))`
stated in the literal nonnegative-orthant residual form of Equation `(2)`:
`b - A *ᵥ x = ν • rB0 A b ξ`, `c - Aᵀ *ᵥ y - s = ν • rC0 c ξ`, `0 ≤ x`, `0 ≤ s`, and
`x * s = μ e`. -/
theorem existsUnique_perturbed_centralPath_nonneg [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ξ μ ν : ℝ} (hA : A.HasFullRowRank)
    (hP : ∃ x, LinearProgramming.IsPrimalFeasible A b x)
    (hD : ∃ y s, IsDualSlackFeasible A c y s) (hξ : 0 < ξ) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hμ : 0 < μ) :
    ∃! sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
      b - A *ᵥ sol.1 = ν • rB0 A b ξ ∧
        c - Aᵀ *ᵥ sol.2.1 - sol.2.2 = ν • rC0 c ξ ∧
        (∀ j, 0 ≤ sol.1 j) ∧ (∀ j, 0 ≤ sol.2.2 j) ∧
        ∀ j, sol.1 j * sol.2.2 j = μ := by
  simpa only [isCentralPathPoint_iff_nonneg hμ, mulVec_eq_perturbedB_iff, dual_eq_perturbedC_iff]
    using existsUnique_perturbed_centralPath hA hP hD hξ hν0 hν1 hμ

end CentralPathExistence

/-! ### 7. Square-Root Central Path Equivalence -/

section SqrtCentralPath

variable {m n : Type*}

/-- For `0 < μ`, the centering equation `x j * s j = μ` is equivalent to `x j * s j / μ = 1`. -/
theorem compSlack_eq_mu_iff_div_eq_one {x s : n → ℝ} {μ : ℝ} (hμ : 0 < μ) (j : n) :
    x j * s j = μ ↔ x j * s j / μ = 1 :=
  (div_eq_one_iff_eq hμ.ne').symm

/-- For `0 < μ`, the centering equation `x j * s j = μ` is equivalent to
`Real.sqrt (x j * s j / μ) = 1`. -/
theorem compSlack_eq_mu_iff_sqrt_div_eq_one {x s : n → ℝ} {μ : ℝ} (hμ : 0 < μ) (j : n) :
    x j * s j = μ ↔ Real.sqrt (x j * s j / μ) = 1 := by
  rw [compSlack_eq_mu_iff_div_eq_one hμ j]
  refine ⟨fun h ↦ by rw [h, Real.sqrt_one], fun h ↦ ?_⟩
  by_cases hnonneg : 0 ≤ x j * s j / μ
  · have hsq : (Real.sqrt (x j * s j / μ)) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h
    rwa [Real.sq_sqrt hnonneg, one_pow] at hsq
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnonneg)] at h
    exact False.elim (zero_ne_one h)

/-- For `0 < x j`, `0 < s j`, and `0 < μ`, the centering equation `x j * s j = μ` is equivalent to
the square-root fixed-point equation `x j * s j / μ = Real.sqrt (x j * s j / μ)`. -/
theorem compSlack_eq_mu_iff_div_eq_sqrt_div {x s : n → ℝ} {μ : ℝ} {j : n}
    (hx : 0 < x j) (hs : 0 < s j) (hμ : 0 < μ) :
    x j * s j = μ ↔ x j * s j / μ = Real.sqrt (x j * s j / μ) := by
  rw [compSlack_eq_mu_iff_div_eq_one hμ j]
  have hu : 0 < x j * s j / μ := div_pos (mul_pos hx hs) hμ
  refine ⟨fun h ↦ by rw [h, Real.sqrt_one], fun h ↦ ?_⟩
  have hsq : (x j * s j / μ) ^ 2 = x j * s j / μ := by
    calc (x j * s j / μ) ^ 2
        = (Real.sqrt (x j * s j / μ)) ^ 2 := by rw [← h]
      _ = x j * s j / μ := Real.sq_sqrt hu.le
  have hfac : (x j * s j / μ) * (x j * s j / μ - 1) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hu.ne')

/-- For `0 < μ`, `LinearProgramming.IsCentralPathPoint A b c μ x y s` is equivalent to primal and
dual equality constraints, strict positivity `x > 0` and `s > 0`, and the coordinatewise
square-root centering equation `x j * s j / μ = Real.sqrt (x j * s j / μ)`. -/
theorem isCentralPathPoint_iff_div_eq_sqrt_div [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {μ : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} (hμ : 0 < μ) :
    LinearProgramming.IsCentralPathPoint A b c μ x y s ↔
      A *ᵥ x = b ∧ Aᵀ *ᵥ y + s = c ∧ (∀ j, 0 < x j) ∧ (∀ j, 0 < s j) ∧
        ∀ j, x j * s j / μ = Real.sqrt (x j * s j / μ) := by
  rw [LinearProgramming.isCentralPathPoint_iff]
  refine ⟨fun ⟨hp, hd, hx, hs, hcs⟩ ↦ ⟨hp, hd, hx, hs,
      fun j ↦ (compSlack_eq_mu_iff_div_eq_sqrt_div (hx j) (hs j) hμ).mp (hcs j)⟩,
    fun ⟨hp, hd, hx, hs, hcs⟩ ↦ ⟨hp, hd, hx, hs,
      fun j ↦ (compSlack_eq_mu_iff_div_eq_sqrt_div (hx j) (hs j) hμ).mpr (hcs j)⟩⟩

end SqrtCentralPath

/-! ### 8. Concrete `Fin 2` Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness satisfying full row rank, primal and dual slack optimality, the
interior-point condition, and unique perturbed central-path existence. -/
theorem exists_perturbed_centralPath_witness_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c : Fin 2 → ℝ),
      A.HasFullRowRank ∧ SatisfiesIPC A b c ∧
        ∃! sol : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
          LinearProgramming.IsCentralPathPoint A (perturbedB A b 2 (1 / 2))
            (perturbedC c 2 (1 / 2)) 1 sol.1 sol.2.1 sol.2.2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let c : Fin 2 → ℝ := fun _ ↦ 2
  have hA : A.HasFullRowRank :=
    Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨y, Matrix.one_mulVec y⟩
  have hxStrict : LinearProgramming.IsStrictPrimalFeasible A b (fun _ ↦ 1) :=
    LinearProgramming.isStrictPrimalFeasible_iff.mpr ⟨by simp [A, b], fun _ ↦ zero_lt_one⟩
  have hdStrict : IsStrictDualSlackFeasible A c (fun _ ↦ 1) (fun _ ↦ 1) := by
    refine isStrictDualSlackFeasible_iff.mpr ⟨?_, fun _ ↦ zero_lt_one⟩
    ext j; simp [A, c]; norm_num
  have hipc : SatisfiesIPC A b c := ⟨⟨fun _ ↦ 1, hxStrict⟩, ⟨fun _ ↦ 1, fun _ ↦ 1, hdStrict⟩⟩
  have hex := existsUnique_perturbed_centralPath (ξ := 2) (μ := 1) (ν := 1 / 2) hA
    ⟨fun _ ↦ 1, hxStrict.to_isPrimalFeasible⟩
    ⟨fun _ ↦ 1, fun _ ↦ 1, hdStrict.to_isDualSlackFeasible⟩
    (by norm_num) (by norm_num) (by norm_num) zero_lt_one
  exact ⟨A, b, c, hA, hipc, hex⟩

end Witnesses

end Papers.arxiv_2102_07223
