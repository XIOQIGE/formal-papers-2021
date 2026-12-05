module

/- Source paper attribution (adapted work):
   Adapted from: Nagisa Sugishita, Andreas Grothey, Ken McKinnon,
   "Incremental cutting-plane method and its application",
   arXiv:2110.12533 (v1), https://arxiv.org/abs/2110.12533.
   Copyright (c) 2021 Nagisa Sugishita, Andreas Grothey, Ken McKinnon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Convex.MaxAffineEnvelope
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Convex.Continuous

/-!
# Incremental Regularized Cutting-Plane Model and Well-Definedness

Formalization of the convex composite optimization problem, the subgradient-norm Lipschitz bridge,
the limited-memory incremental regularized cutting-plane model and proximal iteration, and the
bounded-delay evaluation schedule assumption.

## Main declarations

- **Problem formulation**: `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.totalObj`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.optimalValue`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.optimalSet`.
- **Subgradient-Lipschitz bridge**:
  `Optimization.IncrementalCuttingPlane.nonempty_subdifferential_euclidean_of_convexOn`,
  `Optimization.IncrementalCuttingPlane.lipschitzOn_of_subdifferential_norm_le`,
  `Optimization.IncrementalCuttingPlane.lipschitz_iff_forall_mem_subdifferential_norm_le`.
- **Limited-memory cutting-plane algorithm and well-definedness**:
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.cutWindow`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.componentModel`,
  `Optimization.IncrementalCuttingPlane.subdifferential_componentModel_eq_convexHull`,
  `Optimization.IncrementalCuttingPlane.subdifferential_componentModel_of_empty`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.regCuttingModel`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.strongConvexOn_regCuttingModel`,
  `Optimization.IncrementalCuttingPlane.strongConvexOn_half_regCuttingModel`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.regCuttingPotential`,
  `Optimization.IncrementalCuttingPlane.existsUnique_isMinOn_regCuttingModel`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.regCuttingArgmin`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.IsIncrementalCuttingPlaneSeq`,
  `Optimization.IncrementalCuttingPlane.exists_isIncrementalCuttingPlaneSeq`,
  `Optimization.IncrementalCuttingPlane.exists_isIncrementalCuttingPlaneSeq_euclidean`.
- **Bounded-delay evaluation schedule**:
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.EvaluatesAllWithin`,
  `Optimization.IncrementalCuttingPlane.cutWindow_nonempty_of_evaluatesAllWithin`.

## Source correspondence

Read against `body.tex` (Section 2, lines 38–149):

- Problem `\eqref{eq_cutting_plane_method_on_convex_problems_problem}` (lines 41–68):
  `totalObj`, `optimalValue`, `optimalSet`.
- Bounded subgradients vs. Lipschitz continuity (Assumption `\label{assumption_cp_on_convex_setup}`
  and line 64): `nonempty_subdifferential_euclidean_of_convexOn`,
  `lipschitzOn_of_subdifferential_norm_le`, `lipschitz_iff_forall_mem_subdifferential_norm_le`.
- Algorithm `\label{algo_incremental_cp_on_convex}` and well-definedness (lines 105–133):
  `cutWindow`, `componentModel`, `regCuttingModel`, `strongConvexOn_regCuttingModel`,
  `strongConvexOn_half_regCuttingModel`, `regCuttingPotential`,
  `existsUnique_isMinOn_regCuttingModel`, `regCuttingArgmin`, `IsIncrementalCuttingPlaneSeq`,
  `exists_isIncrementalCuttingPlaneSeq`.
- Schedule assumption `\label{assumption_cp_on_convex_algorithm}` (lines 137–148):
  `EvaluatesAllWithin`, `cutWindow_nonempty_of_evaluatesAllWithin`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane

/-! ### Finite-sum convex optimization problem -/

section ProblemFormulation

variable {E : Type*} {m : ℕ}

/-- Total objective function `f(x) = ∑ i : Fin m, fᵢ i x` of the composite problem. -/
def totalObj (fᵢ : Fin m → E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin m, fᵢ i x

/-- Definitional unfolding of `totalObj`. -/
theorem totalObj_def (fᵢ : Fin m → E → ℝ) (x : E) :
    totalObj fᵢ x = ∑ i : Fin m, fᵢ i x := rfl

/-- Pointwise evaluation formula for `totalObj`. -/
@[simp, grind =]
theorem totalObj_apply (fᵢ : Fin m → E → ℝ) (x : E) :
    totalObj fᵢ x = ∑ i : Fin m, fᵢ i x := rfl

/-- A finite sum of functions convex on `s` is convex on `s`. -/
theorem convexOn_totalObj [AddCommMonoid E] [Module ℝ E] {s : Set E} {fᵢ : Fin m → E → ℝ}
    (hs : Convex ℝ s) (hf : ∀ i : Fin m, ConvexOn ℝ s (fᵢ i)) :
    ConvexOn ℝ s (totalObj fᵢ) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [totalObj_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ (hf i).2 hx hy ha hb hab

/-- A finite sum of continuous functions is continuous. -/
theorem continuous_totalObj [TopologicalSpace E] {fᵢ : Fin m → E → ℝ}
    (hf : ∀ i : Fin m, Continuous (fᵢ i)) : Continuous (totalObj fᵢ) := by
  rw [show totalObj fᵢ = fun x ↦ ∑ i : Fin m, fᵢ i x from funext (totalObj_apply fᵢ)]
  exact continuous_finsetSum Finset.univ fun i _ ↦ hf i

/-- Extended-real optimal value `sInf ((fun x ↦ (totalObj fᵢ x : EReal)) '' X)` over `X`. -/
def optimalValue (X : Set E) (fᵢ : Fin m → E → ℝ) : EReal :=
  sInf ((fun x ↦ (totalObj fᵢ x : EReal)) '' X)

/-- Definitional unfolding of `optimalValue`. -/
theorem optimalValue_def (X : Set E) (fᵢ : Fin m → E → ℝ) :
    optimalValue X fᵢ = sInf ((fun x ↦ (totalObj fᵢ x : EReal)) '' X) := rfl

/-- Every feasible point `x ∈ X` bounds `optimalValue X fᵢ` from above. -/
theorem optimalValue_le {X : Set E} (fᵢ : Fin m → E → ℝ) {x : E} (hx : x ∈ X) :
    optimalValue X fᵢ ≤ (totalObj fᵢ x : EReal) :=
  sInf_le ⟨x, hx, rfl⟩

/-- Lower-bound characterization of `optimalValue X fᵢ`. -/
theorem le_optimalValue_iff {X : Set E} {fᵢ : Fin m → E → ℝ} {a : EReal} :
    a ≤ optimalValue X fᵢ ↔ ∀ x ∈ X, a ≤ (totalObj fᵢ x : EReal) := by
  rw [optimalValue_def, le_sInf_iff]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

/-- When `X` is nonempty, `optimalValue X fᵢ` is strictly below `⊤`. -/
theorem optimalValue_ne_top_of_nonempty {X : Set E} (hX : X.Nonempty) (fᵢ : Fin m → E → ℝ) :
    optimalValue X fᵢ ≠ ⊤ :=
  let ⟨_, hx₀⟩ := hX
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (optimalValue_le fᵢ hx₀)

/-- When `optimalValue X fᵢ = ⊥`, the objective takes arbitrarily small real values on `X`. -/
theorem exists_lt_of_optimalValue_eq_bot {X : Set E} {fᵢ : Fin m → E → ℝ}
    (hbot : optimalValue X fᵢ = ⊥) (M : ℝ) :
    ∃ x ∈ X, totalObj fᵢ x < M := by
  by_contra! hge
  have hle : (M : EReal) ≤ optimalValue X fᵢ :=
    le_optimalValue_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 (hge x hx)
  rw [hbot, le_bot_iff] at hle
  exact EReal.coe_ne_bot M hle

/-- When `X` is nonempty and `optimalValue X fᵢ ≠ ⊥`, every `ε > 0` admits a feasible point within
`ε` of `(optimalValue X fᵢ).toReal`. -/
theorem exists_lt_add_of_optimalValue_ne_bot {X : Set E} (hX : X.Nonempty) {fᵢ : Fin m → E → ℝ}
    (hbot : optimalValue X fᵢ ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ X, totalObj fᵢ x < (optimalValue X fᵢ).toReal + ε := by
  have htop := optimalValue_ne_top_of_nonempty hX fᵢ
  by_contra! hge
  have hle : (((optimalValue X fᵢ).toReal + ε : ℝ) : EReal) ≤ optimalValue X fᵢ :=
    le_optimalValue_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 (hge x hx)
  conv_rhs at hle => rw [← EReal.coe_toReal htop hbot]
  rw [EReal.coe_le_coe_iff] at hle
  linarith

/-- Optimal solution set `{x ∈ X | (totalObj fᵢ x : EReal) = optimalValue X fᵢ}`. -/
def optimalSet (X : Set E) (fᵢ : Fin m → E → ℝ) : Set E :=
  {x ∈ X | (totalObj fᵢ x : EReal) = optimalValue X fᵢ}

/-- Definitional unfolding of `optimalSet`. -/
theorem optimalSet_def (X : Set E) (fᵢ : Fin m → E → ℝ) :
    optimalSet X fᵢ = {x ∈ X | (totalObj fᵢ x : EReal) = optimalValue X fᵢ} := rfl

/-- Membership characterization for `optimalSet`. -/
@[simp, grind =]
theorem mem_optimalSet_iff {X : Set E} {fᵢ : Fin m → E → ℝ} {x : E} :
    x ∈ optimalSet X fᵢ ↔ x ∈ X ∧ (totalObj fᵢ x : EReal) = optimalValue X fᵢ :=
  Iff.rfl

/-- Optimal points in `optimalSet X fᵢ` are exactly feasible global minimizers on `X`. -/
theorem mem_optimalSet_iff_isMinOn {X : Set E} {fᵢ : Fin m → E → ℝ} {x : E} :
    x ∈ optimalSet X fᵢ ↔ x ∈ X ∧ IsMinOn (totalObj fᵢ) X x := by
  rw [mem_optimalSet_iff]
  refine and_congr_right fun hx ↦ ⟨fun heq y hy ↦ ?_, fun hmin ↦ ?_⟩
  · have hle := heq.symm ▸ optimalValue_le fᵢ hy
    exact EReal.coe_le_coe_iff.1 hle
  · exact le_antisymm
      (le_optimalValue_iff.2 fun y hy ↦ EReal.coe_le_coe_iff.2 (hmin hy))
      (optimalValue_le fᵢ hx)

end ProblemFormulation

/-! ### Subgradient-Lipschitz bridge -/

section SubgradientLipschitz

/-- On `EuclideanSpace ℝ (Fin n)`, every globally convex real function is continuous and has a
nonempty subdifferential at every point. -/
theorem nonempty_subdifferential_euclidean_of_convexOn {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    Continuous g ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (g z : EReal)) x).Nonempty := by
  have hcont : Continuous g := hg.locallyLipschitz.continuous
  exact ⟨hcont, fun x ↦ TauCeti.nonempty_subdifferential_innerₗ_coe hg hcont.continuousAt⟩

/-- On any real inner product space, having a subgradient of norm at most `C` at every point of `X`
implies `C`-Lipschitz continuity on `X`. -/
theorem lipschitzOn_of_subdifferential_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {X : Set H} {f : H → ℝ} {C : ℝ}
    (hsub : ∀ x ∈ X,
      ∃ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x, ‖g‖ ≤ C) :
    ∀ x ∈ X, ∀ y ∈ X, |f x - f y| ≤ C * ‖x - y‖ := by
  have hbound (u v : H) (hu : u ∈ X) : f u - f v ≤ C * ‖u - v‖ := by
    obtain ⟨g, hg, hgC⟩ := hsub u hu
    have hineq := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).1 hg v
    rw [innerₗ_apply_apply, real_inner_comm] at hineq
    have hcs : ⟪g, u - v⟫ ≤ C * ‖u - v‖ :=
      (real_inner_le_norm g (u - v)).trans (mul_le_mul_of_nonneg_right hgC (norm_nonneg _))
    rw [show u - v = -(v - u) by abel, inner_neg_right, norm_neg, norm_sub_rev] at hcs
    linarith
  intro x hx y hy
  have hyx := hbound y x hy
  rw [norm_sub_rev] at hyx
  exact abs_le.2 ⟨by linarith, hbound x y hx⟩

/-- On a real Hilbert space, a globally convex continuous function is `C`-Lipschitz (`0 ≤ C`) if
and only if every subgradient at every point has norm at most `C`. -/
theorem lipschitz_iff_forall_mem_subdifferential_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) {C : ℝ} (hC : 0 ≤ C) :
    (∀ x y : H, |f x - f y| ≤ C * ‖x - y‖) ↔
      ∀ x : H, ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x, ‖g‖ ≤ C := by
  classical
  simpa using TauCeti.lipschitzOn_innerₗ_iff_forall_mem_subdifferential_norm_le (Ω := Set.univ)
    isOpen_univ hf hcont.continuousOn hC

end SubgradientLipschitz

/-! ### Limited-memory cutting-plane model and proximal step -/

section CuttingModel

/-- Bounded-memory cut window `B_{k, i} = {l ≤ k | l + 1 ≤ W ∧ i ∈ I (k - l)}`. Using `l + 1 ≤ W`
avoids truncated natural subtraction when `W = 0`. -/
def cutWindow (W : ℕ) {m : ℕ} (I : ℕ → Finset (Fin m)) (k : ℕ) (i : Fin m) : Finset ℕ :=
  (Finset.range (k + 1)).filter fun l ↦ l + 1 ≤ W ∧ i ∈ I (k - l)

/-- Definitional unfolding of `cutWindow`. -/
theorem cutWindow_def (W : ℕ) {m : ℕ} (I : ℕ → Finset (Fin m)) (k : ℕ) (i : Fin m) :
    cutWindow W I k i = (Finset.range (k + 1)).filter fun l ↦ l + 1 ≤ W ∧ i ∈ I (k - l) := rfl

/-- Membership characterization for `cutWindow`. -/
@[simp, grind =]
theorem mem_cutWindow_iff {W m : ℕ} {I : ℕ → Finset (Fin m)} {k : ℕ} {i : Fin m} {l : ℕ} :
    l ∈ cutWindow W I k i ↔ l ≤ k ∧ l + 1 ≤ W ∧ i ∈ I (k - l) := by
  simp [cutWindow_def]

/-- Every index `l` in `cutWindow W I k i` satisfies `l ≤ k`. -/
theorem le_of_mem_cutWindow {W m : ℕ} {I : ℕ → Finset (Fin m)} {k : ℕ} {i : Fin m} {l : ℕ}
    (hl : l ∈ cutWindow W I k i) : l ≤ k :=
  (mem_cutWindow_iff.1 hl).1

/-- Every index `l` in `cutWindow W I k i` satisfies `l < W`. -/
theorem lt_of_mem_cutWindow {W m : ℕ} {I : ℕ → Finset (Fin m)} {k : ℕ} {i : Fin m} {l : ℕ}
    (hl : l ∈ cutWindow W I k i) : l < W :=
  (mem_cutWindow_iff.1 hl).2.1

/-- With zero memory `W = 0`, `cutWindow 0 I k i` is empty. -/
@[simp]
theorem cutWindow_zero_left {m : ℕ} (I : ℕ → Finset (Fin m)) (k : ℕ) (i : Fin m) :
    cutWindow 0 I k i = ∅ := by
  ext l; simp

section ModelsAndStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

/-- Piecewise-affine cutting-plane model `f̂_{k, i}` for the `i`-th component at iteration `k`,
built from `TauCeti.maxAffineFun` over `cutWindow W I k i` when nonempty and `0` otherwise. -/
def componentModel (fᵢ : Fin m → H → ℝ) (W : ℕ) (I : ℕ → Finset (Fin m))
    (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) (i : Fin m) (x : H) : ℝ := by
  classical
  exact if h : (cutWindow W I k i).Nonempty then
    TauCeti.maxAffineFun (cutWindow W I k i) h
      (fun l ↦ fᵢ i (xSeq (k - l))) (fun l ↦ gSeq (k - l) i) (fun l ↦ xSeq (k - l)) x
  else 0

/-- Definitional unfolding of `componentModel`. -/
theorem componentModel_def (fᵢ : Fin m → H → ℝ) (W : ℕ) (I : ℕ → Finset (Fin m))
    (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) (i : Fin m) (x : H) :
    componentModel fᵢ W I xSeq gSeq k i x = by
      classical
      exact if h : (cutWindow W I k i).Nonempty then
        TauCeti.maxAffineFun (cutWindow W I k i) h
          (fun l ↦ fᵢ i (xSeq (k - l))) (fun l ↦ gSeq (k - l) i) (fun l ↦ xSeq (k - l)) x
      else 0 := rfl

/-- Evaluation of `componentModel` when `cutWindow W I k i` is nonempty. -/
theorem componentModel_of_nonempty (fᵢ : Fin m → H → ℝ) (W : ℕ) (I : ℕ → Finset (Fin m))
    (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) (i : Fin m)
    (h : (cutWindow W I k i).Nonempty) (x : H) :
    componentModel fᵢ W I xSeq gSeq k i x =
      TauCeti.maxAffineFun (cutWindow W I k i) h
        (fun l ↦ fᵢ i (xSeq (k - l))) (fun l ↦ gSeq (k - l) i) (fun l ↦ xSeq (k - l)) x := by
  classical
  rw [componentModel_def, dite_eq_left h]

/-- Evaluation of `componentModel` when `cutWindow W I k i` is empty. -/
@[simp, grind =]
theorem componentModel_of_empty (fᵢ : Fin m → H → ℝ) (W : ℕ) (I : ℕ → Finset (Fin m))
    (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) (i : Fin m)
    (h : cutWindow W I k i = ∅) (x : H) :
    componentModel fᵢ W I xSeq gSeq k i x = 0 := by
  classical
  rw [componentModel_def, dite_eq_right (by simp [h])]

/-- Every component cutting-plane model is globally convex on `H`. -/
theorem convexOn_componentModel (fᵢ : Fin m → H → ℝ) (W : ℕ) (I : ℕ → Finset (Fin m))
    (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) (i : Fin m) :
    ConvexOn ℝ Set.univ (componentModel fᵢ W I xSeq gSeq k i) := by
  by_cases h : (cutWindow W I k i).Nonempty
  · have heq : componentModel fᵢ W I xSeq gSeq k i = _ :=
      funext (componentModel_of_nonempty fᵢ W I xSeq gSeq k i h)
    exact heq ▸ TauCeti.convexOn_maxAffineFun h _ _ _
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    have heq : componentModel fᵢ W I xSeq gSeq k i = fun _ ↦ 0 :=
      funext (componentModel_of_empty fᵢ W I xSeq gSeq k i h)
    exact heq ▸ convexOn_const 0 convex_univ

/-- Every component cutting-plane model is continuous on `H`. -/
theorem continuous_componentModel (fᵢ : Fin m → H → ℝ) (W : ℕ) (I : ℕ → Finset (Fin m))
    (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) (i : Fin m) :
    Continuous (componentModel fᵢ W I xSeq gSeq k i) := by
  by_cases h : (cutWindow W I k i).Nonempty
  · have heq : componentModel fᵢ W I xSeq gSeq k i = _ :=
      funext (componentModel_of_nonempty fᵢ W I xSeq gSeq k i h)
    exact heq ▸ TauCeti.continuous_maxAffineFun h _ _ _
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    have heq : componentModel fᵢ W I xSeq gSeq k i = fun _ ↦ 0 :=
      funext (componentModel_of_empty fᵢ W I xSeq gSeq k i h)
    exact heq ▸ continuous_const

/-- Active-cut subdifferential formula for `componentModel` when `cutWindow W I k i` is nonempty. -/
theorem subdifferential_componentModel_eq_convexHull (fᵢ : Fin m → H → ℝ) (W : ℕ)
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) (i : Fin m)
    (h : (cutWindow W I k i).Nonempty) (x : H) :
    TauCeti.subdifferential (innerₗ H)
        (fun y ↦ (componentModel fᵢ W I xSeq gSeq k i y : EReal)) x =
      convexHull ℝ ((fun l ↦ gSeq (k - l) i) ''
        (TauCeti.activeMaxAffineSet (cutWindow W I k i) h (fun l ↦ fᵢ i (xSeq (k - l)))
          (fun l ↦ gSeq (k - l) i) (fun l ↦ xSeq (k - l)) x : Set ℕ)) := by
  simp_rw [componentModel_of_nonempty fᵢ W I xSeq gSeq k i h]
  exact TauCeti.subdifferential_coe_maxAffineFun_eq_convexHull h _ _ _ x

/-- When `cutWindow W I k i` is empty, the subdifferential of `componentModel` is `{0}`. -/
theorem subdifferential_componentModel_of_empty (fᵢ : Fin m → H → ℝ) (W : ℕ)
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) (i : Fin m)
    (h : cutWindow W I k i = ∅) (x : H) :
    TauCeti.subdifferential (innerₗ H)
        (fun y ↦ (componentModel fᵢ W I xSeq gSeq k i y : EReal)) x = {0} := by
  simp_rw [componentModel_of_empty fᵢ W I xSeq gSeq k i h]
  ext g
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun hg ↦ ?_, fun hg y ↦ by simp [hg]⟩
  have hle := hg (x + g)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq, zero_add] at hle
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg g])

/-- Quadratically regularized cutting-plane model
`f̆_k(x) = (∑ i, f̂_{k, i}(x)) + ‖x - x_k‖ ^ 2 / (2 * t_k)`. -/
def regCuttingModel (fᵢ : Fin m → H → ℝ) (W : ℕ) (I : ℕ → Finset (Fin m))
    (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (t : ℕ → ℝ) (k : ℕ) (x : H) : ℝ :=
  (∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i x) + ‖x - xSeq k‖ ^ 2 / (2 * t k)

/-- Definitional unfolding of `regCuttingModel`. -/
theorem regCuttingModel_def (fᵢ : Fin m → H → ℝ) (W : ℕ) (I : ℕ → Finset (Fin m))
    (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (t : ℕ → ℝ) (k : ℕ) (x : H) :
    regCuttingModel fᵢ W I xSeq gSeq t k x =
      (∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i x) + ‖x - xSeq k‖ ^ 2 / (2 * t k) := rfl

private lemma convexOn_sum_componentModel (fᵢ : Fin m → H → ℝ) (W : ℕ) (I : ℕ → Finset (Fin m))
    (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i x) :=
  convexOn_totalObj convex_univ (convexOn_componentModel fᵢ W I xSeq gSeq k)

/-- When `0 < t k`, `regCuttingModel` is `(t k)⁻¹`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_regCuttingModel (fᵢ : Fin m → H → ℝ) (W : ℕ) (I : ℕ → Finset (Fin m))
    (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) {t : ℕ → ℝ} {k : ℕ} (ht : 0 < t k) :
    StrongConvexOn Set.univ (t k)⁻¹ (regCuttingModel fᵢ W I xSeq gSeq t k) := by
  rw [strongConvexOn_iff_convex]
  have hrem (x : H) :
      regCuttingModel fᵢ W I xSeq gSeq t k x - (t k)⁻¹ / 2 * ‖x‖ ^ 2 =
        (∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i x) +
          (-(t k)⁻¹ * ⟪x, xSeq k⟫ + ‖xSeq k‖ ^ 2 / (2 * t k)) := by
    rw [regCuttingModel_def, norm_sub_sq_real x (xSeq k)]
    field_simp [ht.ne']
    ring
  rw [show (fun x ↦ regCuttingModel fᵢ W I xSeq gSeq t k x - (t k)⁻¹ / 2 * ‖x‖ ^ 2) =
      (fun x ↦ ∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i x) +
        (fun x ↦ -(t k)⁻¹ * ⟪x, xSeq k⟫ + ‖xSeq k‖ ^ 2 / (2 * t k)) from funext hrem]
  refine (convexOn_sum_componentModel fᵢ W I xSeq gSeq k).add
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hconst : ‖xSeq k‖ ^ 2 / (2 * t k) =
      a * (‖xSeq k‖ ^ 2 / (2 * t k)) + b * (‖xSeq k‖ ^ 2 / (2 * t k)) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- When `0 < t k`, `regCuttingModel` is also `(2 * t k)⁻¹`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_half_regCuttingModel (fᵢ : Fin m → H → ℝ) (W : ℕ)
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) {t : ℕ → ℝ} {k : ℕ}
    (ht : 0 < t k) :
    StrongConvexOn Set.univ (2 * t k)⁻¹ (regCuttingModel fᵢ W I xSeq gSeq t k) :=
  (strongConvexOn_regCuttingModel fᵢ W I xSeq gSeq ht).mono (inv_anti₀ ht (by linarith))

/-- Extended-real potential `(∑ i, componentModel ... k i x : EReal) + charIndicator X x`
encoding the constrained cutting-plane subproblem for `VariationalAnalysis.proximalOp`. -/
def regCuttingPotential (fᵢ : Fin m → H → ℝ) (X : Set H) (W : ℕ) (I : ℕ → Finset (Fin m))
    (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) (x : H) : EReal :=
  ((∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i x : ℝ) : EReal) +
    VariationalAnalysis.charIndicator X x

/-- Definitional unfolding of `regCuttingPotential`. -/
theorem regCuttingPotential_def (fᵢ : Fin m → H → ℝ) (X : Set H) (W : ℕ)
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) (x : H) :
    regCuttingPotential fᵢ X W I xSeq gSeq k x =
      ((∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i x : ℝ) : EReal) +
        VariationalAnalysis.charIndicator X x := rfl

/-- On `X`, `regCuttingPotential` agrees with the real sum of component models. -/
@[simp, grind =]
theorem regCuttingPotential_of_mem (fᵢ : Fin m → H → ℝ) {X : Set H} (W : ℕ)
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) {x : H}
    (hx : x ∈ X) :
    regCuttingPotential fᵢ X W I xSeq gSeq k x =
      ((∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i x : ℝ) : EReal) := by
  rw [regCuttingPotential_def, VariationalAnalysis.charIndicator_of_mem hx, add_zero]

/-- Outside `X`, `regCuttingPotential` evaluates to `⊤`. -/
@[simp, grind =]
theorem regCuttingPotential_of_notMem (fᵢ : Fin m → H → ℝ) {X : Set H} (W : ℕ)
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) {x : H}
    (hx : x ∉ X) :
    regCuttingPotential fᵢ X W I xSeq gSeq k x = ⊤ := by
  rw [regCuttingPotential_def, VariationalAnalysis.charIndicator_of_notMem hx,
    EReal.coe_add_top]

/-- `regCuttingPotential` never takes the value `⊥`. -/
@[simp]
theorem regCuttingPotential_ne_bot (fᵢ : Fin m → H → ℝ) (X : Set H) (W : ℕ)
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) (x : H) :
    regCuttingPotential fᵢ X W I xSeq gSeq k x ≠ ⊥ := by
  by_cases hx : x ∈ X <;> simp [hx]

/-- When `X` is nonempty, `regCuttingPotential` is a `VariationalAnalysis.IsProperPotential`. -/
theorem isProperPotential_regCuttingPotential (fᵢ : Fin m → H → ℝ) {X : Set H} (hX : X.Nonempty)
    (W : ℕ) (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) :
    VariationalAnalysis.IsProperPotential (regCuttingPotential fᵢ X W I xSeq gSeq k) := by
  obtain ⟨x₀, hx₀⟩ := hX
  exact ⟨regCuttingPotential_ne_bot fᵢ X W I xSeq gSeq k, x₀, by simp [hx₀]⟩

/-- When `X` is convex, the real epigraph of `regCuttingPotential` is convex in `H × ℝ`. -/
theorem convex_epigraph_regCuttingPotential (fᵢ : Fin m → H → ℝ) {X : Set H}
    (hX : Convex ℝ X) (W : ℕ) (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H)
    (k : ℕ) :
    Convex ℝ {p : H × ℝ | regCuttingPotential fᵢ X W I xSeq gSeq k p.1 ≤ (p.2 : EReal)} := by
  have hepi : {p : H × ℝ | regCuttingPotential fᵢ X W I xSeq gSeq k p.1 ≤ (p.2 : EReal)} =
      {p : H × ℝ | p.1 ∈ X ∧ ∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i p.1 ≤ p.2} := by
    ext ⟨z, r⟩
    by_cases hz : z ∈ X
    · simp [hz, EReal.coe_le_coe_iff]
    · simp [hz]
  rw [hepi]
  exact ((convexOn_sum_componentModel fᵢ W I xSeq gSeq k).subset (Set.subset_univ X)
    hX).convex_epigraph

/-- When `X` is closed, `regCuttingPotential` is lower semicontinuous on `H`. -/
theorem lowerSemicontinuous_regCuttingPotential (fᵢ : Fin m → H → ℝ) {X : Set H}
    (hX : IsClosed X) (W : ℕ) (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H)
    (k : ℕ) :
    LowerSemicontinuous (regCuttingPotential fᵢ X W I xSeq gSeq k) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · simp [isClosed_univ]
  rcases eq_or_ne y ⊥ with rfl | hy_bot
  · have hemp : regCuttingPotential fᵢ X W I xSeq gSeq k ⁻¹' Set.Iic ⊥ = ∅ := by
      ext x; simp
    rw [hemp]; exact isClosed_empty
  lift y to ℝ using ⟨hy_top, hy_bot⟩
  have hpre : regCuttingPotential fᵢ X W I xSeq gSeq k ⁻¹' Set.Iic (y : EReal) =
      X ∩ {x : H | ∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i x ≤ y} := by
    ext x
    by_cases hx : x ∈ X
    · simp [hx, EReal.coe_le_coe_iff]
    · simp [hx]
  have hsum_cont : Continuous (fun x : H ↦ ∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i x) :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_componentModel fᵢ W I xSeq gSeq k i
  exact hpre ▸ hX.inter (isClosed_le hsum_cont continuous_const)

private lemma mem_moreauYosidaResolvent_regCuttingPotential_iff
    {fᵢ : Fin m → H → ℝ} {X : Set H} (hX : X.Nonempty) {W : ℕ} {I : ℕ → Finset (Fin m)}
    {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H} {t : ℕ → ℝ} {k : ℕ} {τ : ℝ≥0} (hτ : 0 < τ)
    (ht : (τ : ℝ) = t k) (p : H) :
    p ∈ TauCeti.moreauYosidaResolvent (regCuttingPotential fᵢ X W I xSeq gSeq k)
        τ (xSeq k) ↔
      p ∈ X ∧ IsMinOn (regCuttingModel fᵢ W I xSeq gSeq t k) X p := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  have hval {z : H} (hz : z ∈ X) :
      regCuttingPotential fᵢ X W I xSeq gSeq k z +
          (edist (xSeq k) z ^ 2 / (2 * τ) : ℝ≥0∞) =
        (regCuttingModel fᵢ W I xSeq gSeq t k z : EReal) := by
    rw [regCuttingPotential_of_mem _ _ _ _ _ _ hz,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, ht, ← EReal.coe_add, dist_eq_norm',
      regCuttingModel_def]
  have htop {z : H} (hz : z ∉ X) :
      regCuttingPotential fᵢ X W I xSeq gSeq k z +
          (edist (xSeq k) z ^ 2 / (2 * τ) : ℝ≥0∞) = ⊤ := by
    rw [regCuttingPotential_of_notMem _ _ _ _ _ _ hz,
      EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
  constructor
  · intro hmin
    have hpX : p ∈ X := by
      by_contra hp_not
      obtain ⟨x₀, hx₀⟩ := hX
      have h0 := hmin x₀
      rw [htop hp_not, hval hx₀, top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    refine ⟨hpX, fun z hz ↦ ?_⟩
    have hz' := hmin z
    rw [hval hpX, hval hz, EReal.coe_le_coe_iff] at hz'
    exact hz'
  · rintro ⟨hpX, hmin⟩ z
    by_cases hz : z ∈ X
    · rw [hval hpX, hval hz, EReal.coe_le_coe_iff]; exact hmin hz
    · rw [htop hz]; exact le_top

/-- Proximal update operator `regCuttingArgmin`, defined via `VariationalAnalysis.proximalOp`
applied to `regCuttingPotential` at step size `t k` when `0 < t k` and defaulting to `xSeq k`
otherwise. -/
noncomputable def regCuttingArgmin (fᵢ : Fin m → H → ℝ) (X : Set H) (W : ℕ) (t : ℕ → ℝ)
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) : H :=
  @dite H (0 < t k) (Classical.propDecidable _)
    (fun ht ↦ VariationalAnalysis.proximalOp
      (regCuttingPotential fᵢ X W I xSeq gSeq k) ⟨t k, ht.le⟩ (xSeq k))
    (fun _ ↦ xSeq k)

/-- Definitional unfolding of `regCuttingArgmin`. -/
theorem regCuttingArgmin_def (fᵢ : Fin m → H → ℝ) (X : Set H) (W : ℕ) (t : ℕ → ℝ)
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) (k : ℕ) :
    regCuttingArgmin fᵢ X W t I xSeq gSeq k =
      @dite H (0 < t k) (Classical.propDecidable _)
        (fun ht ↦ VariationalAnalysis.proximalOp
          (regCuttingPotential fᵢ X W I xSeq gSeq k) ⟨t k, ht.le⟩ (xSeq k))
        (fun _ ↦ xSeq k) := rfl

/-- When `0 < t k`, `regCuttingArgmin` equals `VariationalAnalysis.proximalOp` on
`regCuttingPotential`. -/
theorem regCuttingArgmin_eq_proximalOp (fᵢ : Fin m → H → ℝ) (X : Set H) (W : ℕ)
    (t : ℕ → ℝ) (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) {k : ℕ}
    (ht : 0 < t k) :
    regCuttingArgmin fᵢ X W t I xSeq gSeq k =
      VariationalAnalysis.proximalOp
        (regCuttingPotential fᵢ X W I xSeq gSeq k) ⟨t k, ht.le⟩ (xSeq k) := by
  rw [regCuttingArgmin_def, dite_eq_left ht]

/-- When `t k ≤ 0`, `regCuttingArgmin` defaults to `xSeq k`. -/
theorem regCuttingArgmin_of_nonpos (fᵢ : Fin m → H → ℝ) (X : Set H) (W : ℕ) (t : ℕ → ℝ)
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) {k : ℕ} (ht : t k ≤ 0) :
    regCuttingArgmin fᵢ X W t I xSeq gSeq k = xSeq k := by
  rw [regCuttingArgmin_def, dite_eq_right (not_lt.2 ht)]

/-- Uniqueness of constrained minimizers of `regCuttingModel` on a convex set `X`, identifying any
feasible minimizer with `regCuttingArgmin`. -/
theorem eq_regCuttingArgmin_of_isMinOn (fᵢ : Fin m → H → ℝ) {X : Set H} (hX_conv : Convex ℝ X)
    (W : ℕ) {t : ℕ → ℝ} (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H)
    {k : ℕ} (ht : 0 < t k) {p : H} (hp : p ∈ X)
    (hmin : IsMinOn (regCuttingModel fᵢ W I xSeq gSeq t k) X p) :
    p = regCuttingArgmin fᵢ X W t I xSeq gSeq k := by
  have hp_res : p ∈ TauCeti.moreauYosidaResolvent
      (regCuttingPotential fᵢ X W I xSeq gSeq k) ⟨t k, ht.le⟩ (xSeq k) :=
    (mem_moreauYosidaResolvent_regCuttingPotential_iff ⟨p, hp⟩ ht rfl p).2 ⟨hp, hmin⟩
  have hsubsing := VariationalAnalysis.subsingleton_moreauYosidaResolvent
    (φ := regCuttingPotential fᵢ X W I xSeq gSeq k) (τ := ⟨t k, ht.le⟩) ht
    (regCuttingPotential_ne_bot fᵢ X W I xSeq gSeq k)
    (convex_epigraph_regCuttingPotential fᵢ hX_conv W I xSeq gSeq k)
    ⟨p, by simp [hp]⟩ (xSeq k)
  have hsing : TauCeti.moreauYosidaResolvent
      (regCuttingPotential fᵢ X W I xSeq gSeq k) ⟨t k, ht.le⟩ (xSeq k) = {p} := by
    ext y; rw [Set.mem_singleton_iff]
    exact ⟨fun hy ↦ hsubsing hy hp_res, fun h ↦ h ▸ hp_res⟩
  rw [regCuttingArgmin_eq_proximalOp fᵢ X W t I xSeq gSeq ht]
  exact (VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton hsing).symm

end ModelsAndStrongConvexity

section WellDefinedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

/-- On a real Hilbert space, for nonempty closed convex `X` and `0 < t k`, the constrained
regularized cutting-plane subproblem has a unique minimizer on `X`. -/
theorem existsUnique_isMinOn_regCuttingModel (fᵢ : Fin m → H → ℝ) {X : Set H}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (W : ℕ)
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) {t : ℕ → ℝ} {k : ℕ}
    (ht : 0 < t k) :
    ∃! p : H, p ∈ X ∧ IsMinOn (regCuttingModel fᵢ W I xSeq gSeq t k) X p := by
  have hτ : (0 : ℝ≥0) < ⟨t k, ht.le⟩ := ht
  have hex := VariationalAnalysis.existsUnique_mem_moreauYosidaResolvent
    (isProperPotential_regCuttingPotential fᵢ hX_ne W I xSeq gSeq k)
    (convex_epigraph_regCuttingPotential fᵢ hX_conv W I xSeq gSeq k)
    (lowerSemicontinuous_regCuttingPotential fᵢ hX_cl W I xSeq gSeq k)
    hτ (xSeq k)
  simpa only [mem_moreauYosidaResolvent_regCuttingPotential_iff hX_ne hτ (t := t) rfl] using hex

private lemma regCuttingArgmin_spec (fᵢ : Fin m → H → ℝ) {X : Set H} (hX_ne : X.Nonempty)
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (W : ℕ) {t : ℕ → ℝ}
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) {k : ℕ} (ht : 0 < t k) :
    regCuttingArgmin fᵢ X W t I xSeq gSeq k ∈ X ∧
      IsMinOn (regCuttingModel fᵢ W I xSeq gSeq t k) X
        (regCuttingArgmin fᵢ X W t I xSeq gSeq k) := by
  rw [regCuttingArgmin_eq_proximalOp fᵢ X W t I xSeq gSeq ht]
  have hmem := VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent
    (isProperPotential_regCuttingPotential fᵢ hX_ne W I xSeq gSeq k)
    (convex_epigraph_regCuttingPotential fᵢ hX_conv W I xSeq gSeq k)
    (lowerSemicontinuous_regCuttingPotential fᵢ hX_cl W I xSeq gSeq k)
    (τ := ⟨t k, ht.le⟩) ht (xSeq k)
  exact (mem_moreauYosidaResolvent_regCuttingPotential_iff hX_ne ht rfl _).1 hmem

/-- When `X` is nonempty closed convex and `0 < t k`, `regCuttingArgmin` belongs to `X`. -/
theorem regCuttingArgmin_mem (fᵢ : Fin m → H → ℝ) {X : Set H} (hX_ne : X.Nonempty)
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (W : ℕ) {t : ℕ → ℝ}
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) {k : ℕ} (ht : 0 < t k) :
    regCuttingArgmin fᵢ X W t I xSeq gSeq k ∈ X :=
  (regCuttingArgmin_spec fᵢ hX_ne hX_cl hX_conv W I xSeq gSeq ht).1

/-- When `X` is nonempty closed convex and `0 < t k`, `regCuttingArgmin` minimizes
`regCuttingModel` over `X`. -/
theorem isMinOn_regCuttingArgmin (fᵢ : Fin m → H → ℝ) {X : Set H} (hX_ne : X.Nonempty)
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (W : ℕ) {t : ℕ → ℝ}
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) {k : ℕ} (ht : 0 < t k) :
    IsMinOn (regCuttingModel fᵢ W I xSeq gSeq t k) X
      (regCuttingArgmin fᵢ X W t I xSeq gSeq k) :=
  (regCuttingArgmin_spec fᵢ hX_ne hX_cl hX_conv W I xSeq gSeq ht).2

end WellDefinedness

/-! ### Incremental cutting-plane trajectories and existence -/

section Trajectories

/-- Predicate asserting that `(xSeq, gSeq)` is generated by the incremental regularized
cutting-plane method with memory `W`, step sizes `t`, and evaluation schedule `I`. -/
def IsIncrementalCuttingPlaneSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (fᵢ : Fin m → H → ℝ) (X : Set H) (W : ℕ) (t : ℕ → ℝ)
    (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) : Prop :=
  xSeq 0 ∈ X ∧
    (∀ k : ℕ, ∀ i ∈ I k,
      gSeq k i ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) (xSeq k)) ∧
    (∀ k : ℕ, xSeq (k + 1) = regCuttingArgmin fᵢ X W t I xSeq gSeq k)

/-- Definitional unfolding of `IsIncrementalCuttingPlaneSeq`. -/
theorem isIncrementalCuttingPlaneSeq_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (fᵢ : Fin m → H → ℝ) (X : Set H) (W : ℕ)
    (t : ℕ → ℝ) (I : ℕ → Finset (Fin m)) (xSeq : ℕ → H) (gSeq : ℕ → Fin m → H) :
    IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq =
      (xSeq 0 ∈ X ∧
        (∀ k : ℕ, ∀ i ∈ I k,
          gSeq k i ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) (xSeq k)) ∧
        (∀ k : ℕ, xSeq (k + 1) = regCuttingArgmin fᵢ X W t I xSeq gSeq k)) := rfl

/-- Logical equivalence characterizing `IsIncrementalCuttingPlaneSeq`. -/
@[simp, grind =]
theorem isIncrementalCuttingPlaneSeq_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} {fᵢ : Fin m → H → ℝ} {X : Set H} {W : ℕ}
    {t : ℕ → ℝ} {I : ℕ → Finset (Fin m)} {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H} :
    IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq ↔
      xSeq 0 ∈ X ∧
        (∀ k : ℕ, ∀ i ∈ I k,
          gSeq k i ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) (xSeq k)) ∧
        (∀ k : ℕ, xSeq (k + 1) = regCuttingArgmin fᵢ X W t I xSeq gSeq k) := Iff.rfl

private lemma regCuttingArgmin_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} {fᵢ : Fin m → H → ℝ} {X : Set H} {W : ℕ} {t : ℕ → ℝ}
    {I : ℕ → Finset (Fin m)} {xSeq₁ xSeq₂ : ℕ → H} {gSeq₁ gSeq₂ : ℕ → Fin m → H} {k : ℕ}
    (hx : ∀ j ≤ k, xSeq₁ j = xSeq₂ j) (hg : ∀ j ≤ k, gSeq₁ j = gSeq₂ j) :
    regCuttingArgmin fᵢ X W t I xSeq₁ gSeq₁ k = regCuttingArgmin fᵢ X W t I xSeq₂ gSeq₂ k := by
  have hcomp (i : Fin m) (y : H) :
      componentModel fᵢ W I xSeq₁ gSeq₁ k i y = componentModel fᵢ W I xSeq₂ gSeq₂ k i y := by
    by_cases hne : (cutWindow W I k i).Nonempty
    · rw [componentModel_of_nonempty _ _ _ _ _ _ _ hne,
        componentModel_of_nonempty _ _ _ _ _ _ _ hne]
      refine le_antisymm ?_ ?_
      · rw [TauCeti.maxAffineFun_le_iff]; intro l hl
        have hkl : k - l ≤ k := Nat.sub_le k l
        rw [hx (k - l) hkl, hg (k - l) hkl]
        exact TauCeti.le_maxAffineFun hne (fun j ↦ fᵢ i (xSeq₂ (k - j)))
          (fun j ↦ gSeq₂ (k - j) i) (fun j ↦ xSeq₂ (k - j)) hl y
      · rw [TauCeti.maxAffineFun_le_iff]; intro l hl
        have hkl : k - l ≤ k := Nat.sub_le k l
        rw [← hx (k - l) hkl, ← hg (k - l) hkl]
        exact TauCeti.le_maxAffineFun hne (fun j ↦ fᵢ i (xSeq₁ (k - j)))
          (fun j ↦ gSeq₁ (k - j) i) (fun j ↦ xSeq₁ (k - j)) hl y
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [componentModel_of_empty _ _ _ _ _ _ _ hne, componentModel_of_empty _ _ _ _ _ _ _ hne]
  have hpot : regCuttingPotential fᵢ X W I xSeq₁ gSeq₁ k =
      regCuttingPotential fᵢ X W I xSeq₂ gSeq₂ k := by
    ext y; simp [regCuttingPotential_def, hcomp]
  simp only [regCuttingArgmin_def, hpot, hx k le_rfl]

section HilbertTrajectories

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

/-- Every iterate `xSeq k` of an incremental cutting-plane trajectory remains feasible in `X`. -/
theorem mem_of_isIncrementalCuttingPlaneSeq {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {W : ℕ} {t : ℕ → ℝ} (ht : ∀ k, 0 < t k)
    {I : ℕ → Finset (Fin m)} {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq) (k : ℕ) :
    xSeq k ∈ X := by
  induction k with
  | zero => exact hseq.1
  | succ k _ =>
    rw [hseq.2.2 k]
    exact regCuttingArgmin_mem fᵢ ⟨xSeq 0, hseq.1⟩ hX_cl hX_conv W I xSeq gSeq (ht k)

/-- At each step `k`, `xSeq (k + 1)` minimizes `regCuttingModel ... k` over `X`. -/
theorem isMinOn_succ_of_isIncrementalCuttingPlaneSeq {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {W : ℕ} {t : ℕ → ℝ}
    {I : ℕ → Finset (Fin m)} {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq) {k : ℕ} (ht : 0 < t k) :
    IsMinOn (regCuttingModel fᵢ W I xSeq gSeq t k) X (xSeq (k + 1)) := by
  rw [hseq.2.2 k]
  exact isMinOn_regCuttingArgmin fᵢ ⟨xSeq 0, hseq.1⟩ hX_cl hX_conv W I xSeq gSeq ht

/-- Existence of an incremental cutting-plane trajectory from any feasible starting point `x₀ ∈ X`
whenever `X` is closed and convex, `0 < t k`, and every `fᵢ i` is subdifferentiable on `X`. -/
theorem exists_isIncrementalCuttingPlaneSeq (fᵢ : Fin m → H → ℝ) {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {x₀ : H} (hx₀ : x₀ ∈ X) (W : ℕ)
    {t : ℕ → ℝ} (ht : ∀ k, 0 < t k) (I : ℕ → Finset (Fin m))
    (hsub : ∀ (i : Fin m) (x : H), x ∈ X →
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty) :
    ∃ xSeq gSeq, xSeq 0 = x₀ ∧ IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq := by
  classical
  let chooseG (i : Fin m) (x : H) : H := if hx : x ∈ X then (hsub i x hx).some else 0
  let prefixPair : ℕ → (ℕ → H) × (ℕ → Fin m → H) :=
    Nat.rec (fun _ ↦ x₀, fun _ i ↦ chooseG i x₀) fun n p ↦
      let xNext := regCuttingArgmin fᵢ X W t I p.1 p.2 n
      (fun j ↦ if j ≤ n then p.1 j else xNext,
        fun j ↦ if j ≤ n then p.2 j else fun i ↦ chooseG i xNext)
  let xSeq : ℕ → H := fun n ↦ (prefixPair n).1 n
  let gSeq : ℕ → Fin m → H := fun n ↦ (prefixPair n).2 n
  have hrec (n : ℕ) : prefixPair (n + 1) =
      let xNext := regCuttingArgmin fᵢ X W t I (prefixPair n).1 (prefixPair n).2 n
      (fun j ↦ if j ≤ n then (prefixPair n).1 j else xNext,
        fun j ↦ if j ≤ n then (prefixPair n).2 j else fun i ↦ chooseG i xNext) := rfl
  have hadd (j d : ℕ) :
      (prefixPair (j + d)).1 j = xSeq j ∧ (prefixPair (j + d)).2 j = gSeq j := by
    induction d with
    | zero => simp [xSeq, gSeq]
    | succ d ih =>
      rw [← add_assoc, hrec (j + d)]
      simp only [Nat.le_add_right j d, ↓reduceIte]; exact ih
  have hprefix_agree (n j : ℕ) (hj : j ≤ n) :
      (prefixPair n).1 j = xSeq j ∧ (prefixPair n).2 j = gSeq j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; exact hadd j d
  have hsucc (k : ℕ) : xSeq (k + 1) = regCuttingArgmin fᵢ X W t I xSeq gSeq k := by
    dsimp only [xSeq]; rw [hrec k]; dsimp only; rw [ite_eq_right (Nat.not_succ_le_self k)]
    exact regCuttingArgmin_congr (fun j hj ↦ (hprefix_agree k j hj).1)
      (fun j hj ↦ (hprefix_agree k j hj).2)
  have hx_mem (k : ℕ) : xSeq k ∈ X := by
    induction k with
    | zero => simpa [xSeq, prefixPair] using hx₀
    | succ k _ =>
      rw [hsucc k]; exact regCuttingArgmin_mem fᵢ ⟨x₀, hx₀⟩ hX_cl hX_conv W I xSeq gSeq (ht k)
  have hg_val (k : ℕ) (i : Fin m) : gSeq k i = chooseG i (xSeq k) := by
    cases k with
    | zero => rfl
    | succ k =>
      dsimp only [gSeq, xSeq]; rw [hrec k]; dsimp only
      rw [ite_eq_right (Nat.not_succ_le_self k), ite_eq_right (Nat.not_succ_le_self k)]
  refine ⟨xSeq, gSeq, rfl, hx_mem 0, fun k i _ ↦ ?_, hsucc⟩
  rw [hg_val k i]; dsimp only [chooseG]; rw [dite_eq_left (hx_mem k)]
  exact (hsub i (xSeq k) (hx_mem k)).some_mem

/-- Euclidean specialization of `exists_isIncrementalCuttingPlaneSeq`: subdifferentiability is
derived automatically from global convexity `ConvexOn ℝ Set.univ (fᵢ i)`. -/
theorem exists_isIncrementalCuttingPlaneSeq_euclidean {n : ℕ}
    (fᵢ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (fᵢ i))
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) (W : ℕ) {t : ℕ → ℝ} (ht : ∀ k, 0 < t k)
    (I : ℕ → Finset (Fin m)) :
    ∃ xSeq gSeq, xSeq 0 = x₀ ∧ IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq :=
  exists_isIncrementalCuttingPlaneSeq fᵢ hX_cl hX_conv hx₀ W ht I
    fun i x _ ↦ (nonempty_subdifferential_euclidean_of_convexOn (hf i)).2 x

end HilbertTrajectories

end Trajectories

end CuttingModel

/-! ### Bounded-delay evaluation schedule assumption -/

section EvaluationSchedule

/-- Assumption that every component `i : Fin m` is evaluated at least once in every `W`
consecutive iterations `k, k + 1, ..., k + W - 1`. -/
def EvaluatesAllWithin (W : ℕ) {m : ℕ} (I : ℕ → Finset (Fin m)) : Prop :=
  ∀ k : ℕ, ∀ i : Fin m, ∃ l < W, i ∈ I (k + l)

/-- Definitional unfolding of `EvaluatesAllWithin`. -/
theorem evaluatesAllWithin_def (W : ℕ) {m : ℕ} (I : ℕ → Finset (Fin m)) :
    EvaluatesAllWithin W I = (∀ k : ℕ, ∀ i : Fin m, ∃ l < W, i ∈ I (k + l)) := rfl

/-- Logical equivalence characterizing `EvaluatesAllWithin`. -/
@[simp, grind =]
theorem evaluatesAllWithin_iff {W m : ℕ} {I : ℕ → Finset (Fin m)} :
    EvaluatesAllWithin W I ↔ ∀ k : ℕ, ∀ i : Fin m, ∃ l < W, i ∈ I (k + l) := Iff.rfl

/-- Under `EvaluatesAllWithin W I` with `1 ≤ W`, every component `i` has a nonempty cut window
`cutWindow W I k i` for all `k ≥ W - 1`. -/
theorem cutWindow_nonempty_of_evaluatesAllWithin {W m : ℕ} {I : ℕ → Finset (Fin m)}
    (hW : 1 ≤ W) (hI : EvaluatesAllWithin W I) {k : ℕ} (hk : W - 1 ≤ k) (i : Fin m) :
    (cutWindow W I k i).Nonempty := by
  obtain ⟨r, hrW, hmem⟩ := hI (k - (W - 1)) i
  refine ⟨(W - 1) - r, mem_cutWindow_iff.2 ⟨?_, ?_, ?_⟩⟩
  · omega
  · omega
  · have heq : k - ((W - 1) - r) = k - (W - 1) + r := by omega
    rwa [heq]

end EvaluationSchedule

end Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane

end
