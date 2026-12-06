module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Alejandro Carderera, and
   Sebastian Pokutta, "FrankWolfe.jl: A high-performance and flexible toolbox for Frank-Wolfe
   algorithms and Conditional Gradients", arXiv:2104.06675 (2021-04-14),
   https://arxiv.org/abs/2104.06675. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Extrema

/-!
# Frank–Wolfe Problem Setup, Oracles, Algorithm 2.1, and Dual Gap

Formalizes the core optimization framework of Sections 1 and 2 of Mathieu Besançon, Alejandro
Carderera, and Sebastian Pokutta, *FrankWolfe.jl: A high-performance and flexible toolbox for
Frank-Wolfe algorithms and Conditional Gradients* (`main.tex`),
including:

1. **Constrained convex optimization setup (Section 1)**: minimization of a convex continuously
   differentiable objective `f : X → ℝ` over a compact convex feasible set `C ⊆ X` in a real
   Hilbert space `X`, attainment of global minima, and vanishing dual gap at optimality.
2. **Linear Minimization Oracle (`IsLinearMin`, Equation (1))**: attainment on nonempty
   compact sets, equivalence with maximizing alignment against the negative gradient, and
   existence of an extreme-point minimizer on nonempty compact convex sets via Krein–Milman.
3. **Vanilla Frank–Wolfe Algorithm (`IsVanillaFWSeq`, Algorithm 2.1)**: iterate feasibility
   invariance for stepsizes in `[0, 1]` (matching the convex-combination prose in `main.tex`
   lines 125–126, strengthening the `γ_t > 0` requirement on line 136), convex-hull atom sparsity
   after `t` steps, and existence of extreme-point trajectories on nonempty compact convex sets.
4. **Frank–Wolfe / dual gap (`dualGap`, Section 2)**: upper bound on the primal optimality gap
   `f x_t - f xStar ≤ ⟪g x_t, x_t - v_t⟫_ℝ` (reflecting the supporting-hyperplane inequality at
   iterate `x_t` rather than an arbitrary `x` as printed in `main.tex` line 167), maximality over
   `C`, bridge to `TauCeti.frankWolfeGap`, optimality characterization, and `O(1 / t)` /
   `O(1 / K)` convergence rates under `L`-smoothness and the agnostic stepsize `2 / (t + 2)`. See
   `README.md#formalization-notes` and `Papers/arxiv_2104_06675/WitnessesAndErrata.lean` for
   concrete counterexamples.

## Main declarations

- `Papers.arxiv_2104_06675.IsLinearMin`, `Papers.arxiv_2104_06675.isLinearMin_def`,
  `Papers.arxiv_2104_06675.isLinearMin_iff`: Linear Minimization Oracle optimality predicate
  (Equation (1)).
- `Papers.arxiv_2104_06675.isLinearMin_iff_isMaxOn_neg_inner`,
  `Papers.arxiv_2104_06675.exists_isLinearMin_of_isCompact`,
  `Papers.arxiv_2104_06675.isExposed_setOf_isLinearMin`,
  `Papers.arxiv_2104_06675.exists_mem_extremePoints_isLinearMin_of_isCompact`: negative-gradient
  alignment equivalence and extreme-point LMO existence.
- `Papers.arxiv_2104_06675.IsVanillaFWSeq`, `Papers.arxiv_2104_06675.isVanillaFWSeq_def`,
  `Papers.arxiv_2104_06675.isVanillaFWSeq_iff`: Algorithm 2.1 trajectory predicate.
- `Papers.arxiv_2104_06675.IsVanillaFWSeq.mem_of_mem_Icc`,
  `Papers.arxiv_2104_06675.IsVanillaFWSeq.mem_convexHull_init_insert_image`,
  `Papers.arxiv_2104_06675.exists_isVanillaFWSeq_of_isCompact`: feasibility invariance, convex-hull
  atom sparsity, and existence of extreme-point trajectories.
- `Papers.arxiv_2104_06675.dualGap`, `Papers.arxiv_2104_06675.dualGap_def`,
  `Papers.arxiv_2104_06675.dualGap_eq_frankWolfeGap`, `Papers.arxiv_2104_06675.dualGap_isGreatest`,
  `Papers.arxiv_2104_06675.dualGap_nonneg`, `Papers.arxiv_2104_06675.sub_le_dualGap`,
  `Papers.arxiv_2104_06675.sub_le_dualGap_of_hasGradientAt`,
  `Papers.arxiv_2104_06675.dualGap_eq_zero_iff_isMinOn`,
  `Papers.arxiv_2104_06675.exists_isMinOn_and_dualGap_zero_of_isCompact`: Frank–Wolfe dual gap
  certificates, Section 1 attainment, and `TauCeti` bridges.
- `Papers.arxiv_2104_06675.IsVanillaFWSeq.isFrankWolfeSeqOn_agnostic`,
  `Papers.arxiv_2104_06675.sub_le_of_isVanillaFWSeq_agnostic`,
  `Papers.arxiv_2104_06675.exists_dualGap_le_of_isVanillaFWSeq_agnostic`: `O(1 / t)` primal
  convergence and `O(1 / K)` minimum dual-gap rate for the agnostic stepsize rule.

## Source correspondence

- Section 1 (`main.tex`, lines 96–103):
  `Papers.arxiv_2104_06675.exists_isMinOn_and_dualGap_zero_of_isCompact`.
- Section 2, Equation (1) (lines 117–127): `Papers.arxiv_2104_06675.IsLinearMin`,
  `Papers.arxiv_2104_06675.isLinearMin_iff_isMaxOn_neg_inner`,
  `Papers.arxiv_2104_06675.exists_isLinearMin_of_isCompact`,
  `Papers.arxiv_2104_06675.isExposed_setOf_isLinearMin`,
  `Papers.arxiv_2104_06675.exists_mem_extremePoints_isLinearMin_of_isCompact`.
- Section 2, Algorithm 2.1 (lines 125–156): `Papers.arxiv_2104_06675.IsVanillaFWSeq`,
  `Papers.arxiv_2104_06675.IsVanillaFWSeq.mem_of_mem_Icc`,
  `Papers.arxiv_2104_06675.IsVanillaFWSeq.mem_convexHull_init_insert_image`,
  `Papers.arxiv_2104_06675.exists_isVanillaFWSeq_of_isCompact`.
- Section 2, dual gap display (lines 163–170): `Papers.arxiv_2104_06675.dualGap`,
  `Papers.arxiv_2104_06675.dualGap_eq_frankWolfeGap`, `Papers.arxiv_2104_06675.dualGap_isGreatest`,
  `Papers.arxiv_2104_06675.sub_le_dualGap`, `Papers.arxiv_2104_06675.dualGap_eq_zero_iff_isMinOn`.
-/

public section

open Filter Set Topology
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2104_06675

section OptimizationAndLMO

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Linear Minimization Oracle (LMO) optimality predicate: `v` lies in `C` and minimizes
`x ↦ ⟪d, x⟫_ℝ` over `C`. -/
@[expose, nolint defsWithUnderscore]
def IsLinearMin (C : Set X) (d v : X) : Prop :=
  v ∈ C ∧ ∀ x ∈ C, ⟪d, v⟫_ℝ ≤ ⟪d, x⟫_ℝ

/-- Definitional unfolding of `IsLinearMin`. -/
theorem isLinearMin_def (C : Set X) (d v : X) :
    IsLinearMin C d v = (v ∈ C ∧ ∀ x ∈ C, ⟪d, v⟫_ℝ ≤ ⟪d, x⟫_ℝ) := rfl

/-- Characterization of `IsLinearMin`. -/
@[simp, grind =]
theorem isLinearMin_iff {C : Set X} {d v : X} :
    IsLinearMin C d v ↔ v ∈ C ∧ ∀ x ∈ C, ⟪d, v⟫_ℝ ≤ ⟪d, x⟫_ℝ := Iff.rfl

/-- An LMO minimizer lies in `C`. -/
theorem IsLinearMin.mem {C : Set X} {d v : X} (hv : IsLinearMin C d v) : v ∈ C := hv.1

/-- An LMO minimizer satisfies `⟪d, v⟫_ℝ ≤ ⟪d, x⟫_ℝ` for every `x ∈ C`. -/
theorem IsLinearMin.inner_le {C : Set X} {d v x : X} (hv : IsLinearMin C d v) (hx : x ∈ C) :
    ⟪d, v⟫_ℝ ≤ ⟪d, x⟫_ℝ := hv.2 x hx

/-- Minimizing `⟪d, v⟫_ℝ` over `C` is equivalent to maximizing alignment `⟪-d, v - x⟫_ℝ` with
the negative direction `-d` from any reference point `x`. -/
theorem isLinearMin_iff_isMaxOn_neg_inner (C : Set X) (d v x : X) :
    IsLinearMin C d v ↔ v ∈ C ∧ IsMaxOn (fun u ↦ ⟪-d, u - x⟫_ℝ) C v := by
  refine ⟨fun ⟨hv, hmin⟩ ↦ ⟨hv, fun u hu ↦ ?_⟩, fun ⟨hv, hmax⟩ ↦ ⟨hv, fun u hu ↦ ?_⟩⟩
  · have hle := hmin u hu
    change ⟪-d, u - x⟫_ℝ ≤ ⟪-d, v - x⟫_ℝ
    simp only [inner_neg_left, inner_sub_right]
    linarith
  · have hle : ⟪-d, u - x⟫_ℝ ≤ ⟪-d, v - x⟫_ℝ := hmax hu
    simp only [inner_neg_left, inner_sub_right] at hle
    linarith

/-- On any nonempty compact subset `C`, the linear minimization problem admits a minimizer. -/
theorem exists_isLinearMin_of_isCompact {C : Set X}
    (hCcomp : IsCompact C) (hCne : C.Nonempty) (d : X) :
    ∃ v, IsLinearMin C d v := by
  have hcont : ContinuousOn (fun x : X ↦ ⟪d, x⟫_ℝ) C :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨v, hvC, hvmin⟩ := hCcomp.exists_isMinOn hCne hcont
  exact ⟨v, hvC, fun x hx ↦ hvmin hx⟩

/-- The LMO argmin set `{v ∈ C | ∀ x ∈ C, ⟪d, v⟫_ℝ ≤ ⟪d, x⟫_ℝ}` is an exposed face of `C`. -/
theorem isExposed_setOf_isLinearMin (C : Set X) (d : X) :
    IsExposed ℝ C {v | IsLinearMin C d v} := by
  intro _
  refine ⟨-innerSL ℝ d, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, isLinearMin_iff, neg_apply, innerSL_apply_apply, neg_le_neg_iff]

/-- On any nonempty compact convex subset `C` of a real inner product space, the linear
minimization problem admits an extreme-point minimizer `v ∈ C.extremePoints ℝ`. -/
theorem exists_mem_extremePoints_isLinearMin_of_isCompact {C : Set X}
    (hCcomp : IsCompact C) (hCne : C.Nonempty) (d : X) :
    ∃ v ∈ C.extremePoints ℝ, IsLinearMin C d v := by
  have hexp : IsExposed ℝ C {v | IsLinearMin C d v} := isExposed_setOf_isLinearMin C d
  obtain ⟨v₀, hv₀⟩ := exists_isLinearMin_of_isCompact hCcomp hCne d
  have hFcomp : IsCompact {v | IsLinearMin C d v} := hexp.isCompact hCcomp
  obtain ⟨v, hvF_ext⟩ := hFcomp.extremePoints_nonempty ⟨v₀, hv₀⟩
  exact ⟨v, hexp.isExtreme.extremePoints_subset_extremePoints hvF_ext,
    extremePoints_subset hvF_ext⟩

end OptimizationAndLMO

section VanillaFW

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Trajectory predicate for Algorithm 2.1 (standard Frank–Wolfe): starting from `x 0 ∈ C`, each
iteration computes an LMO atom `v t` for `g (x t)` over `C` and sets
`x (t + 1) = x t + γ t • (v t - x t)`. -/
@[expose, nolint defsWithUnderscore]
def IsVanillaFWSeq (C : Set X) (g : X → X) (γ : ℕ → ℝ) (x v : ℕ → X) : Prop :=
  x 0 ∈ C ∧ ∀ t : ℕ, IsLinearMin C (g (x t)) (v t) ∧ x (t + 1) = x t + γ t • (v t - x t)

/-- Definitional unfolding of `IsVanillaFWSeq`. -/
theorem isVanillaFWSeq_def (C : Set X) (g : X → X) (γ : ℕ → ℝ) (x v : ℕ → X) :
    IsVanillaFWSeq C g γ x v =
      (x 0 ∈ C ∧ ∀ t : ℕ, IsLinearMin C (g (x t)) (v t) ∧
        x (t + 1) = x t + γ t • (v t - x t)) := rfl

/-- Characterization of `IsVanillaFWSeq`. -/
@[simp, grind =]
theorem isVanillaFWSeq_iff {C : Set X} {g : X → X} {γ : ℕ → ℝ} {x v : ℕ → X} :
    IsVanillaFWSeq C g γ x v ↔
      x 0 ∈ C ∧ ∀ t : ℕ, IsLinearMin C (g (x t)) (v t) ∧
        x (t + 1) = x t + γ t • (v t - x t) := Iff.rfl

/-- Convex combination rewrite of the Frank–Wolfe update `x + γ • (v - x)`. -/
lemma add_smul_sub_eq_convex_combo (x v : X) (γ : ℝ) :
    x + γ • (v - x) = (1 - γ) • x + γ • v := by
  module

/-- Feasibility invariance of Algorithm 2.1: whenever `C` is convex and `γ t ∈ [0, 1]` for every
`t`, all iterates `x t` stay inside `C`. -/
theorem IsVanillaFWSeq.mem_of_mem_Icc {C : Set X} {g : X → X} {γ : ℕ → ℝ} {x v : ℕ → X}
    (hC : Convex ℝ C) (hγ : ∀ t, γ t ∈ Icc (0 : ℝ) 1)
    (hseq : IsVanillaFWSeq C g γ x v) (t : ℕ) :
    x t ∈ C := by
  induction t with
  | zero => exact hseq.1
  | succ k ih =>
    have hstep := (hseq.2 k).2
    have hvC := (hseq.2 k).1.mem
    rw [hstep, add_smul_sub_eq_convex_combo]
    exact hC ih hvC (sub_nonneg.2 (hγ k).2) (hγ k).1 (sub_add_cancel 1 (γ k))

/-- Convex-hull atom sparsity of Algorithm 2.1: after `t` iterations with stepsizes in `[0, 1]`,
`x t` lies in the convex hull of `{x 0} ∪ v '' Finset.range t` (at most `t + 1` points). -/
theorem IsVanillaFWSeq.mem_convexHull_init_insert_image {C : Set X} {g : X → X} {γ : ℕ → ℝ}
    {x v : ℕ → X} (hγ : ∀ t, γ t ∈ Icc (0 : ℝ) 1)
    (hseq : IsVanillaFWSeq C g γ x v) (t : ℕ) :
    x t ∈ convexHull ℝ (insert (x 0) (v '' ↑(Finset.range t))) := by
  induction t with
  | zero =>
    exact subset_convexHull ℝ _ (mem_insert (x 0) _)
  | succ k ih =>
    have hsub : insert (x 0) (v '' ↑(Finset.range k)) ⊆
        insert (x 0) (v '' ↑(Finset.range (k + 1))) := by
      refine insert_subset_insert (image_mono ?_)
      intro j hj
      exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hj)))
    have hxk : x k ∈ convexHull ℝ (insert (x 0) (v '' ↑(Finset.range (k + 1)))) :=
      convexHull_mono hsub ih
    have hvk : v k ∈ convexHull ℝ (insert (x 0) (v '' ↑(Finset.range (k + 1)))) :=
      subset_convexHull ℝ _ (mem_insert_of_mem _
        ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_self k)), rfl⟩)
    rw [(hseq.2 k).2]
    exact (convex_convexHull ℝ (insert (x 0) (v '' ↑(Finset.range (k + 1))))).add_smul_sub_mem
      hxk hvk (hγ k)

/-- On any nonempty compact subset `C` of a real inner product space, starting from any `x₀ ∈ C`
there exists an Algorithm 2.1 trajectory `(x, v)` with extreme-point LMO atoms
`v t ∈ C.extremePoints ℝ`. -/
theorem exists_isVanillaFWSeq_of_isCompact {C : Set X}
    (hCcomp : IsCompact C) (g : X → X) (γ : ℕ → ℝ) {x₀ : X} (hx₀ : x₀ ∈ C) :
    ∃ x v : ℕ → X, x 0 = x₀ ∧ IsVanillaFWSeq C g γ x v ∧ ∀ t, v t ∈ C.extremePoints ℝ := by
  classical
  have hne : C.Nonempty := ⟨x₀, hx₀⟩
  choose lmo hlmo_ext hlmo_min using
    fun d : X ↦ exists_mem_extremePoints_isLinearMin_of_isCompact hCcomp hne d
  let x : ℕ → X := fun t ↦ Nat.recOn t x₀ fun k xk ↦ xk + γ k • (lmo (g xk) - xk)
  let v : ℕ → X := fun t ↦ lmo (g (x t))
  exact ⟨x, v, rfl, ⟨hx₀, fun t ↦ ⟨hlmo_min (g (x t)), rfl⟩⟩, fun t ↦ hlmo_ext (g (x t))⟩

end VanillaFW

section DualGap

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The Frank–Wolfe gap (or dual gap) `⟪g x, x - v⟫_ℝ` at iterate `x` and LMO atom `v`. -/
@[expose, nolint defsWithUnderscore]
def dualGap (g : X → X) (x v : X) : ℝ := ⟪g x, x - v⟫_ℝ

/-- Definitional unfolding of `dualGap`. -/
theorem dualGap_def (g : X → X) (x v : X) : dualGap g x v = ⟪g x, x - v⟫_ℝ := rfl

/-- Simplification of `dualGap`. -/
@[simp, grind =]
theorem dualGap_apply (g : X → X) (x v : X) : dualGap g x v = ⟪g x, x - v⟫_ℝ := rfl

/-- On any set `C`, an LMO minimizer `v` for `g x` realizes `dualGap g x v` as the maximum of
`u ↦ ⟪g x, x - u⟫_ℝ` over `C`. -/
theorem dualGap_isGreatest {C : Set X} {g : X → X} {x v : X} (hv : IsLinearMin C (g x) v) :
    IsGreatest ((fun u ↦ ⟪g x, x - u⟫_ℝ) '' C) (dualGap g x v) := by
  refine ⟨⟨v, hv.mem, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  rw [dualGap_def, inner_sub_right, inner_sub_right]
  linarith [hv.inner_le hu]

/-- Identification of `dualGap g x v` with `TauCeti.frankWolfeGap` whenever `v` is an LMO
minimizer for `g x` over `C`. -/
theorem dualGap_eq_frankWolfeGap {C : Set X} {g : X → X} {x v : X}
    (hv : IsLinearMin C (g x) v) :
    dualGap g x v = TauCeti.frankWolfeGap C (fun z ↦ (innerSL ℝ (g z)).toLinearMap) x := by
  rw [TauCeti.frankWolfeGap_def]
  exact (dualGap_isGreatest hv).csSup_eq.symm

/-- Nonnegativity of `dualGap g x v` at any feasible point `x ∈ C` when `v` is an LMO minimizer
for `g x` over `C`. -/
theorem dualGap_nonneg {C : Set X} {g : X → X} {x v : X}
    (hx : x ∈ C) (hv : IsLinearMin C (g x) v) : 0 ≤ dualGap g x v := by
  have hle := (dualGap_isGreatest hv).2 ⟨x, hx, rfl⟩
  simpa [sub_self, inner_zero_right] using hle

private lemma convexOn_add_inner_le {C : Set X} {f : X → ℝ}
    (hf : ConvexOn ℝ C f) {y : X} (hy : y ∈ C) {ℓ : X →L[ℝ] ℝ}
    (hfd : HasFDerivWithinAt f ℓ C y) {w : X} (hw : w ∈ C) :
    f y + ℓ (w - y) ≤ f w := by
  have hloc : IsLocalMinOn (fun z ↦ f z - f z) C y :=
    IsMinOn.isLocalMinOn (isMinOn_iff.2 fun _ _ ↦ by simp)
  exact hf.add_le_of_isLocalMinOn_sub hy hfd hloc w hw

/-- **Dual gap inequality (Section 2, `main.tex` line 167)**: for a convex function `f` on convex
`C` with Fréchet derivative `innerSL ℝ (g x)` at `x ∈ C`, any LMO minimizer `v` for `g x` over
`C`, and any `xStar ∈ C`,
`f x - f xStar ≤ ⟪g x, x - xStar⟫_ℝ ≤ dualGap g x v`. -/
theorem sub_le_dualGap {C : Set X} {f : X → ℝ} {g : X → X} {x v xStar : X}
    (hf : ConvexOn ℝ C f) (hdf : HasFDerivWithinAt f (innerSL ℝ (g x)) C x)
    (hx : x ∈ C) (hxStar : xStar ∈ C) (hv : IsLinearMin C (g x) v) :
    f x - f xStar ≤ ⟪g x, x - xStar⟫_ℝ ∧ ⟪g x, x - xStar⟫_ℝ ≤ dualGap g x v := by
  have hsupp := convexOn_add_inner_le hf hx hdf hxStar
  have h1 : f x - f xStar ≤ ⟪g x, x - xStar⟫_ℝ := by
    simp only [innerSL_apply_apply, inner_sub_right] at hsupp ⊢
    linarith
  have h2 : ⟪g x, x - xStar⟫_ℝ ≤ dualGap g x v :=
    (dualGap_isGreatest hv).2 ⟨xStar, hxStar, rfl⟩
  exact ⟨h1, h2⟩

/-- Hilbert-space `HasGradientAt` specialization of `sub_le_dualGap`. -/
theorem sub_le_dualGap_of_hasGradientAt [CompleteSpace X] {C : Set X} {f : X → ℝ} {g : X → X}
    {x v xStar : X} (hf : ConvexOn ℝ C f) (hg : HasGradientAt f (g x) x)
    (hx : x ∈ C) (hxStar : xStar ∈ C) (hv : IsLinearMin C (g x) v) :
    f x - f xStar ≤ ⟪g x, x - xStar⟫_ℝ ∧ ⟪g x, x - xStar⟫_ℝ ≤ dualGap g x v := by
  have hdf : HasFDerivWithinAt f (innerSL ℝ (g x)) C x := by
    have hfd := hg.hasFDerivAt.hasFDerivWithinAt (s := C)
    simpa only [toDual_eq_innerSL] using hfd
  exact sub_le_dualGap hf hdf hx hxStar hv
where
  toDual_eq_innerSL (u : X) : InnerProductSpace.toDual ℝ X u = innerSL ℝ u := by
    ext w; simp

/-- **Zero-gap optimality characterization**: for convex `f` on convex `C` with derivative
`innerSL ℝ (g z)` within `C`, and any LMO minimizer `v` for `g x` over `C`, `dualGap g x v = 0`
if and only if `x` minimizes `f` on `C`. -/
theorem dualGap_eq_zero_iff_isMinOn {C : Set X} {f : X → ℝ} {g : X → X} {x v : X}
    (hC : Convex ℝ C) (hf : ConvexOn ℝ C f)
    (hdf : ∀ y ∈ C, HasFDerivWithinAt f (innerSL ℝ (g y)) C y)
    (hx : x ∈ C) (hv : IsLinearMin C (g x) v) :
    dualGap g x v = 0 ↔ IsMinOn f C x := by
  have hbdd : BddAbove ((fun s ↦ (innerSL ℝ (g x)).toLinearMap (x - s)) '' C) :=
    ⟨dualGap g x v, by
      rintro _ ⟨s, hs, rfl⟩
      exact (dualGap_isGreatest hv).2 ⟨s, hs, rfl⟩⟩
  rw [dualGap_eq_frankWolfeGap hv]
  exact TauCeti.frankWolfeGap_eq_zero_iff_isMinOn hC hf hdf hx hbdd

/-- Global minimum attainment and vanishing dual gap on a nonempty compact convex set `C`
(Section 1 setup). -/
theorem exists_isMinOn_and_dualGap_zero_of_isCompact [CompleteSpace X] {C : Set X} {f : X → ℝ}
    (hCcomp : IsCompact C) (hCconv : Convex ℝ C) (hCne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hdiff : ∀ y ∈ C, DifferentiableAt ℝ f y) :
    ∃ xStar ∈ C, IsMinOn f C xStar ∧
      ∃ v ∈ C.extremePoints ℝ, IsLinearMin C (∇ f xStar) v ∧ dualGap (∇ f) xStar v = 0 := by
  have hcont : ContinuousOn f C := fun y hy ↦ (hdiff y hy).continuousAt.continuousWithinAt
  obtain ⟨xStar, hxStar, hmin⟩ := hCcomp.exists_isMinOn hCne hcont
  obtain ⟨v, hv_ext, hv_min⟩ :=
    exists_mem_extremePoints_isLinearMin_of_isCompact hCcomp hCne (∇ f xStar)
  have hdf : ∀ y ∈ C, HasFDerivWithinAt f (innerSL ℝ (∇ f y)) C y := fun y hy ↦ by
    have hfd := (hdiff y hy).hasGradientAt.hasFDerivAt.hasFDerivWithinAt (s := C)
    simpa only [show InnerProductSpace.toDual ℝ X (∇ f y) = innerSL ℝ (∇ f y) from by
      ext w; simp] using hfd
  have hgap : dualGap (∇ f) xStar v = 0 :=
    (dualGap_eq_zero_iff_isMinOn hCconv hf hdf hxStar hv_min).2 hmin
  exact ⟨xStar, hxStar, hmin, v, hv_ext, hv_min, hgap⟩

/-- Any Algorithm 2.1 trajectory using the agnostic stepsize `TauCeti.frankWolfeStepSize`
(`2 / (t + 2)`) on a convex set `C` is an exact `TauCeti.IsFrankWolfeSeqOn` trajectory for
any curvature parameter `Ccurv`. -/
theorem IsVanillaFWSeq.isFrankWolfeSeqOn_agnostic {C : Set X} (Ccurv : ℝ) {g : X → X}
    {x v : ℕ → X} (hC : Convex ℝ C)
    (hseq : IsVanillaFWSeq C g TauCeti.frankWolfeStepSize x v) :
    TauCeti.IsFrankWolfeSeqOn C Ccurv 0
      (fun z ↦ (innerSL ℝ (g z)).toLinearMap) x := by
  rw [TauCeti.isFrankWolfeSeqOn_iff]
  refine ⟨fun t ↦ hseq.mem_of_mem_Icc hC TauCeti.frankWolfeStepSize_mem_Icc t, fun t ↦ ?_⟩
  refine ⟨v t, (hseq.2 t).1.mem, ?_, fun z hz ↦ ?_⟩
  · rw [(hseq.2 t).2, add_smul_sub_eq_convex_combo]
  · simp only [mul_zero, zero_mul, add_zero, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_sub_right]
    linarith [(hseq.2 t).1.inner_le hz]

/-- **`O(1 / t)` primal suboptimality rate** for Algorithm 2.1 with agnostic stepsize `2 / (t + 2)`
when minimizing a convex `L`-smooth function over a bounded convex set `C`. -/
theorem sub_le_of_isVanillaFWSeq_agnostic {C : Set X} {L : ℝ} {f : X → ℝ} {g : X → X}
    {x v : ℕ → X} {xStar : X} (hC : Convex ℝ C) (hbdd : Bornology.IsBounded C)
    (hf : ConvexOn ℝ C f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hseq : IsVanillaFWSeq C g TauCeti.frankWolfeStepSize x v)
    (hxStar : xStar ∈ C) {t : ℕ} (ht : 1 ≤ t) :
    f (x t) - f xStar ≤ 2 * (L * Metric.diam C ^ 2) / ((t : ℝ) + 2) := by
  have hcurv : TauCeti.HasJaggiCurvatureOn C (L * Metric.diam C ^ 2) f
      (fun z ↦ (innerSL ℝ (g z)).toLinearMap) :=
    TauCeti.hasJaggiCurvatureOn_of_isBounded_quad_upper_bound hC hbdd hsmooth.nonneg
      fun a _ b _ ↦ hsmooth.apply_le_add_inner_add_div_norm_sq a b
  have hsupp : ∀ y ∈ C, ∀ w ∈ C, f y + (innerSL ℝ (g y)).toLinearMap (w - y) ≤ f w :=
    fun y hy w hw ↦ convexOn_add_inner_le hf hy (hsmooth.hasFDerivAt y).hasFDerivWithinAt hw
  have hfw := hseq.isFrankWolfeSeqOn_agnostic (L * Metric.diam C ^ 2) hC
  simpa using TauCeti.sub_le_of_isFrankWolfeSeqOn le_rfl hcurv hsupp hfw hxStar ht

/-- **`O(1 / K)` minimum dual-gap certificate** over iterations `t ∈ [K, 2K]` for Algorithm 2.1
with agnostic stepsize `2 / (t + 2)`. -/
theorem exists_dualGap_le_of_isVanillaFWSeq_agnostic {C : Set X} {L : ℝ} {f : X → ℝ} {g : X → X}
    {x v : ℕ → X} {xStar : X} (hC : Convex ℝ C) (hbdd : Bornology.IsBounded C)
    (hf : ConvexOn ℝ C f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hseq : IsVanillaFWSeq C g TauCeti.frankWolfeStepSize x v)
    (hxStar : xStar ∈ C) (hmin : IsMinOn f C xStar) {K : ℕ} (hK : 1 ≤ K) :
    ∃ t ∈ Finset.Icc K (2 * K),
      dualGap g (x t) (v t) ≤ 9 * (L * Metric.diam C ^ 2) / (2 * ((K : ℝ) + 1)) := by
  have hcurv : TauCeti.HasJaggiCurvatureOn C (L * Metric.diam C ^ 2) f
      (fun z ↦ (innerSL ℝ (g z)).toLinearMap) :=
    TauCeti.hasJaggiCurvatureOn_of_isBounded_quad_upper_bound hC hbdd hsmooth.nonneg
      fun a _ b _ ↦ hsmooth.apply_le_add_inner_add_div_norm_sq a b
  have hsupp : ∀ y ∈ C, ∀ w ∈ C, f y + (innerSL ℝ (g y)).toLinearMap (w - y) ≤ f w :=
    fun y hy w hw ↦ convexOn_add_inner_le hf hy (hsmooth.hasFDerivAt y).hasFDerivWithinAt hw
  have hfw := hseq.isFrankWolfeSeqOn_agnostic (L * Metric.diam C ^ 2) hC
  have hbdd_gap : ∀ t, BddAbove
      ((fun s ↦ (innerSL ℝ (g (x t))).toLinearMap (x t - s)) '' C) := fun t ↦
    ⟨dualGap g (x t) (v t), by
      rintro _ ⟨s, hs, rfl⟩
      exact (dualGap_isGreatest (hseq.2 t).1).2 ⟨s, hs, rfl⟩⟩
  obtain ⟨t, ht, hle⟩ := TauCeti.exists_frankWolfeGap_le_of_exact
    hcurv hsupp hfw hbdd_gap hxStar hmin hK
  rw [← dualGap_eq_frankWolfeGap (hseq.2 t).1] at hle
  exact ⟨t, ht, hle⟩

end DualGap

end Papers.arxiv_2104_06675
