module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Muthukumar, Ajay K. Sharma, Vivek Kumar,
   "Weighted composition operators between weighted Hardy spaces on rooted trees",
   arXiv:2112.08323v1, https://arxiv.org/abs/2112.08323. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08323.BinaryTree
public import Papers.arxiv_2112_08323.Bounded
public import Papers.arxiv_2112_08323.Compact
public import Papers.arxiv_2112_08323.Isometric

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Weighted Separation Constructions and Concrete Binary-Tree Witnesses

This module formalizes the weighted operator separation constructions from Section 7 of
P. Muthukumar, Ajay K. Sharma, and Vivek Kumar, *Weighted composition operators between weighted
Hardy spaces on rooted trees* (`arXiv:2112.08323v1`), together with concrete unconditional
realizations on the infinite rooted binary tree `(binaryTreeGraph, [])`, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2112_08323.linearDistWeight`, `Papers.arxiv_2112_08323.sqDistWeight`,
  `Papers.arxiv_2112_08323.invDistWeight`: canonical radial weights $|x| + 1$, $(|x| + 1)^2$,
  and $1 / (|x| + 1)$ on a rooted graph, together with positivity (`IsWeight`), unboundedness of
  their ratios on infinite locally finite trees, and decay along geodesic sphere rays.
* `Papers.arxiv_2112_08323.radialDecayRatioSymbol`,
  `Papers.arxiv_2112_08323.compact_weightedComp_unbounded_comp_of_not_bddAbove`,
  `Papers.arxiv_2112_08323.compact_weightedComp_unbounded_comp_distWeights`: separation showing
  that $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ ($0 < p \le \infty$)
  can be compact while $C_\varphi$ is unbounded.
* `Papers.arxiv_2112_08323.compact_weightedComp_unbounded_mul_of_not_bddAbove`,
  `Papers.arxiv_2112_08323.compact_weightedComp_unbounded_mul_invDistWeight`: separation showing
  that $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ ($0 < p \le \infty$)
  can be compact while $M_\psi$ is unbounded.
* `Papers.arxiv_2112_08323.oddRayInvWeightSymbol`,
  `Papers.arxiv_2112_08323.evenRayCollapse`,
  `Papers.arxiv_2112_08323.rayNormalizedFun`,
  `Papers.arxiv_2112_08323.compact_weightedComp_unbounded_mul_and_comp`: separation showing that
  $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ ($0 < p < \infty$) can
  be compact even when both $M_\psi$ and $C_\varphi$ are unbounded.
* `Papers.arxiv_2112_08323.binaryTree_compact_weightedComp_unbounded_comp`,
  `Papers.arxiv_2112_08323.binaryTree_compact_weightedComp_unbounded_mul`,
  `Papers.arxiv_2112_08323.binaryTree_compact_weightedComp_unbounded_mul_and_comp`,
  `Papers.arxiv_2112_08323.binaryTree_exists_nonIdentity_isometry_top_top`: concrete
  parameter-free witnesses on `(binaryTreeGraph, [])` (`List Bool`) for all three weighted
  separation phenomena and for a non-injective surjective parent-shift isometry on
  $\mathbb{T}_{1,\infty}$.

## Source correspondence

* `main.tex`,  (lines 1472–1566):
  - Fourth example (lines 1472–1484): $W_{\psi,\varphi}$ compact while $C_\varphi$ is unbounded.
  - Fifth example (lines 1486–1505): $W_{\psi,\varphi}$ compact while $M_\psi$ is unbounded.
  - Sixth example (lines 1507–1565): $W_{\psi,\varphi}$ compact while both $M_\psi$ and $C_\varphi$
    are unbounded.
* `main.tex`,  (lines 1252–1257): concrete
  non-identity surjective isometric weighted composition operator on $\mathbb{T}_{\sigma,\infty}$.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_08323

/-! ### Canonical radial weights on infinite rooted trees -/

/-- The affine radial weight $\sigma(x) = \mathrm{dist}_T(o, x) + 1$ on a rooted graph $(T, o)$. -/
noncomputable def linearDistWeight {V : Type*} (T : SimpleGraph V) (o : V) (x : V) : ℝ :=
  (T.dist o x : ℝ) + 1

/-- Unapplied unfolding equation for `linearDistWeight`. -/
theorem linearDistWeight_def {V : Type*} (T : SimpleGraph V) (o : V) :
    linearDistWeight T o = fun x ↦ (T.dist o x : ℝ) + 1 := by rfl

/-- Pointwise formula for `linearDistWeight`. -/
@[simp, grind =]
theorem linearDistWeight_apply {V : Type*} (T : SimpleGraph V) (o : V) (x : V) :
    linearDistWeight T o x = (T.dist o x : ℝ) + 1 := by rfl

/-- `linearDistWeight T o` is a strictly positive weight function on $V$. -/
theorem isWeight_linearDistWeight {V : Type*} (T : SimpleGraph V) (o : V) :
    IsWeight (linearDistWeight T o) :=
  isWeight_iff.mpr fun x ↦ by rw [linearDistWeight_apply]; positivity

/-- The quadratic radial weight $\sigma(x) = (\mathrm{dist}_T(o, x) + 1)^2$ on a rooted graph
$(T, o)$. -/
noncomputable def sqDistWeight {V : Type*} (T : SimpleGraph V) (o : V) (x : V) : ℝ :=
  ((T.dist o x : ℝ) + 1) ^ 2

/-- Unapplied unfolding equation for `sqDistWeight`. -/
theorem sqDistWeight_def {V : Type*} (T : SimpleGraph V) (o : V) :
    sqDistWeight T o = fun x ↦ ((T.dist o x : ℝ) + 1) ^ 2 := by rfl

/-- Pointwise formula for `sqDistWeight`. -/
@[simp, grind =]
theorem sqDistWeight_apply {V : Type*} (T : SimpleGraph V) (o : V) (x : V) :
    sqDistWeight T o x = ((T.dist o x : ℝ) + 1) ^ 2 := by rfl

/-- `sqDistWeight T o` is a strictly positive weight function on $V$. -/
theorem isWeight_sqDistWeight {V : Type*} (T : SimpleGraph V) (o : V) :
    IsWeight (sqDistWeight T o) :=
  isWeight_iff.mpr fun x ↦ by rw [sqDistWeight_apply]; positivity

/-- The reciprocal radial weight $\sigma(x) = 1 / (\mathrm{dist}_T(o, x) + 1)$ on a rooted graph
$(T, o)$. -/
noncomputable def invDistWeight {V : Type*} (T : SimpleGraph V) (o : V) (x : V) : ℝ :=
  1 / ((T.dist o x : ℝ) + 1)

/-- Unapplied unfolding equation for `invDistWeight`. -/
theorem invDistWeight_def {V : Type*} (T : SimpleGraph V) (o : V) :
    invDistWeight T o = fun x ↦ 1 / ((T.dist o x : ℝ) + 1) := by rfl

/-- Pointwise formula for `invDistWeight`. -/
@[simp, grind =]
theorem invDistWeight_apply {V : Type*} (T : SimpleGraph V) (o : V) (x : V) :
    invDistWeight T o x = 1 / ((T.dist o x : ℝ) + 1) := by rfl

/-- `invDistWeight T o` is a strictly positive weight function on $V$. -/
theorem isWeight_invDistWeight {V : Type*} (T : SimpleGraph V) (o : V) :
    IsWeight (invDistWeight T o) :=
  isWeight_iff.mpr fun x ↦ by rw [invDistWeight_apply]; positivity

/-- On an infinite locally finite tree, graph distance from the root is unbounded above. -/
theorem not_bddAbove_range_dist {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] [Infinite V]
    (hT : T.IsTree) (o : V) :
    ¬ BddAbove (Set.range (T.dist o)) := by
  rintro ⟨M, hM⟩
  have hsub : (Set.univ : Set V) ⊆ {x : V | T.dist o x ≤ M} := fun x _ ↦ hM ⟨x, rfl⟩
  exact Set.infinite_univ ((finite_dist_le hT o M).subset hsub)

/-- On an infinite locally finite tree, the ratio `sqDistWeight / linearDistWeight` is unbounded
above. -/
theorem not_bddAbove_sqDistWeight_div_linearDistWeight {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] (hT : T.IsTree) (o : V) :
    ¬ BddAbove (Set.range fun x : V ↦ sqDistWeight T o x / linearDistWeight T o x) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨x, hx⟩ := levelSphere_nonempty hT o n
  have hdx : T.dist o x = n := (mem_levelSphere hT o n).mp hx
  have hle : sqDistWeight T o x / linearDistWeight T o x ≤ M := hM ⟨x, rfl⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [sqDistWeight_apply, linearDistWeight_apply, hdx, sq, mul_div_cancel_right₀ _ hpos.ne'] at hle
  linarith

/-- On an infinite locally finite tree, the reciprocal `1 / invDistWeight` is unbounded above. -/
theorem not_bddAbove_one_div_invDistWeight {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] (hT : T.IsTree) (o : V) :
    ¬ BddAbove (Set.range fun x : V ↦ 1 / invDistWeight T o x) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨x, hx⟩ := levelSphere_nonempty hT o n
  have hdx : T.dist o x = n := (mem_levelSphere hT o n).mp hx
  have hle : 1 / invDistWeight T o x ≤ M := hM ⟨x, rfl⟩
  rw [invDistWeight_apply, hdx, one_div_one_div] at hle
  linarith

/-- Along any sphere ray $x_n \in D_n$, the reciprocal radial weight `invDistWeight T o (x_ray n)`
converges to $0$ as $n \to \infty$. -/
theorem tendsto_invDistWeight_along_ray {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o : V} {x_ray : ℕ → V} (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    Tendsto (fun n : ℕ ↦ invDistWeight T o (x_ray n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdn : T.dist o (x_ray n) = n := (mem_levelSphere hT o n).mp (hx n)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [invDistWeight_apply, hdn, Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hpos)]
  have hgt : 1 / ε < (n : ℝ) + 1 := by
    have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  exact (div_lt_iff₀ hpos).mpr ((div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm _ _))

/-! ### Compact $W_{\psi,\varphi}$ with unbounded $C_\varphi$ -/

private theorem compMap_id_eq {V : Type*} : compMap (id : V → V) = LinearMap.id := by
  ext f x
  simp

/-- The radial-decay weight-ratio symbol
$\psi(x) = \frac{1}{1 + \mathrm{dist}_T(o, x)} \frac{\sigma_1(x)}{\sigma_2(x)}$. -/
noncomputable def radialDecayRatioSymbol {V : Type*} (T : SimpleGraph V) (o : V)
    (σ₁ σ₂ : V → ℝ) (x : V) : ℂ :=
  (1 / ((1 + (T.dist o x : ℝ)) : ℂ)) * ((σ₁ x / σ₂ x : ℝ) : ℂ)

/-- Unapplied unfolding equation for `radialDecayRatioSymbol`. -/
theorem radialDecayRatioSymbol_def {V : Type*} (T : SimpleGraph V) (o : V) (σ₁ σ₂ : V → ℝ) :
    radialDecayRatioSymbol T o σ₁ σ₂ =
      fun x ↦ (1 / ((1 + (T.dist o x : ℝ)) : ℂ)) * ((σ₁ x / σ₂ x : ℝ) : ℂ) := by rfl

/-- Pointwise formula for `radialDecayRatioSymbol`. -/
@[simp, grind =]
theorem radialDecayRatioSymbol_apply {V : Type*} (T : SimpleGraph V) (o : V) (σ₁ σ₂ : V → ℝ)
    (x : V) :
    radialDecayRatioSymbol T o σ₁ σ₂ x =
      (1 / ((1 + (T.dist o x : ℝ)) : ℂ)) * ((σ₁ x / σ₂ x : ℝ) : ℂ) := by rfl

/-- Whenever $\sigma_2 / \sigma_1$ is unbounded above on $V$, the identity composition operator
$C_{\mathrm{id}} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ ($0 < p \le \infty$) is
unbounded. -/
theorem not_isBoundedHardyOp_comp_id_of_not_bddAbove {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p)
    (hunb : ¬ BddAbove (Set.range fun x : V ↦ σ₂ x / σ₁ x)) :
    ¬ IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (compMap id) := by
  rw [compMap_id_eq, isBoundedHardyOp_id_iff hp]
  exact hunb

/-- For any positive weights $\sigma_1, \sigma_2$, the weighted symbol expression
$\frac{\sigma_2(x)}{\sigma_1(x)} \|\psi(x)\|$ for $\psi = \mathrm{radialDecayRatioSymbol}$ tends to
$0$ as $\mathrm{dist}_T(o, x) \to \infty$. -/
theorem tendsto_weightRatio_mul_norm_radialDecayRatioSymbol {V : Type*} (T : SimpleGraph V)
    (o : V) {σ₁ σ₂ : V → ℝ} (hσ₁ : IsWeight σ₁) (hσ₂ : IsWeight σ₂) :
    Tendsto (fun x : V ↦ σ₂ x / σ₁ x * ‖radialDecayRatioSymbol T o σ₁ σ₂ x‖)
      (Filter.comap (T.dist o) atTop) (𝓝 0) := by
  have hnn : ∀ x : V, 0 ≤ σ₂ x / σ₁ x * ‖radialDecayRatioSymbol T o σ₁ σ₂ x‖ := fun x ↦
    mul_nonneg (div_nonneg (hσ₂.nonneg x) (hσ₁.nonneg x)) (norm_nonneg _)
  rw [tendsto_zero_comap_dist_iff T o hnn]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨M, fun y hy ↦ ?_⟩
  have hd_pos : (0 : ℝ) < 1 + (T.dist o y : ℝ) := by positivity
  have hpos₁ := hσ₁.pos y
  have hpos₂ := hσ₂.pos y
  have heq : σ₂ y / σ₁ y * ‖radialDecayRatioSymbol T o σ₁ σ₂ y‖ =
      1 / (1 + (T.dist o y : ℝ)) := by
    have hcast : ((1 + (T.dist o y : ℝ) : ℝ) : ℂ) = (1 : ℂ) + ((T.dist o y : ℝ) : ℂ) := by
      push_cast; rfl
    rw [radialDecayRatioSymbol_apply, norm_mul, norm_div, norm_one,
      show ‖(1 : ℂ) + ((T.dist o y : ℝ) : ℂ)‖ = 1 + (T.dist o y : ℝ) by
        rw [← hcast, Complex.norm_real, Real.norm_of_nonneg hd_pos.le],
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg hpos₁.le hpos₂.le)]
    field_simp [hpos₁.ne', hpos₂.ne', hd_pos.ne']
  rw [heq]
  have hgt : 1 / ε < 1 + (T.dist o y : ℝ) := by
    have hle : (M : ℝ) ≤ (T.dist o y : ℝ) := Nat.cast_le.mpr hy
    linarith
  exact (div_lt_iff₀ hd_pos).mpr ((div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm _ _))

/-- For any positive weights $\sigma_1, \sigma_2$ and $0 < p \le \infty$, the weighted composition
operator $W_{\psi,\mathrm{id}} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ with
$\psi = \mathrm{radialDecayRatioSymbol}$ is compact. -/
theorem isCompactHardyOp_weightedComp_radialDecayRatioSymbol {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
      (weightedCompMap (radialDecayRatioSymbol T o σ₁ σ₂) id) := by
  rw [← mulMap_eq_weightedCompMap, isCompactHardyOp_mul_iff hp]
  exact tendsto_weightRatio_mul_norm_radialDecayRatioSymbol T o hσ₁ hσ₂

/-- Whenever $\sigma_2 / \sigma_1$ is unbounded above and $0 < p \le \infty$, taking $\varphi =
\mathrm{id}$ and $\psi = \mathrm{radialDecayRatioSymbol}$ yields a compact weighted composition
operator $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ whose underlying
composition operator $C_\varphi$ is unbounded. -/
theorem compact_weightedComp_unbounded_comp_of_not_bddAbove {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p)
    (hunb : ¬ BddAbove (Set.range fun x : V ↦ σ₂ x / σ₁ x)) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
        (weightedCompMap (radialDecayRatioSymbol T o σ₁ σ₂) id) ∧
      ¬ IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (compMap id) :=
  ⟨isCompactHardyOp_weightedComp_radialDecayRatioSymbol hp,
    not_isBoundedHardyOp_comp_id_of_not_bddAbove hp hunb⟩

/-- On any infinite locally finite tree and for every $0 < p \le \infty$, choosing
$\sigma_1(x) = |x| + 1$ and $\sigma_2(x) = (|x| + 1)^2$ with $\varphi = \mathrm{id}$ and
$\psi = \mathrm{radialDecayRatioSymbol}$ produces a compact operator
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ while $C_\varphi$ is
unbounded. -/
theorem compact_weightedComp_unbounded_comp_distWeights {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] (hT : T.IsTree) (o : V) {p : ℝ≥0∞} (hp : 0 < p) :
    IsCompactHardyOp T hT o
        (linearDistWeight T o) (isWeight_linearDistWeight T o) p
        (sqDistWeight T o) (isWeight_sqDistWeight T o) p
        (weightedCompMap
          (radialDecayRatioSymbol T o (linearDistWeight T o) (sqDistWeight T o)) id) ∧
      ¬ IsBoundedHardyOp T hT o
        (linearDistWeight T o) (isWeight_linearDistWeight T o) p
        (sqDistWeight T o) (isWeight_sqDistWeight T o) p
        (compMap id) :=
  compact_weightedComp_unbounded_comp_of_not_bddAbove hp
    (not_bddAbove_sqDistWeight_div_linearDistWeight hT o)

/-! ### Compact $W_{\psi,\varphi}$ with unbounded $M_\psi$ -/

/-- On an infinite locally finite tree, the reciprocal weight function $\psi = 1 / \sigma_2$
belongs to $\mathbb{T}_{\sigma_2,p}$ with unit norm $\|\psi\|_{\sigma_2,p} = 1$ for every
$0 < p \le \infty$. -/
theorem mem_and_hardyNorm_invWeight {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] [Infinite V]
    (hT : T.IsTree) (o : V) {σ₂ : V → ℝ} (hσ₂ : IsWeight σ₂) {p : ℝ≥0∞} (hp : 0 < p) :
    MemWeightedTreeHardy T o σ₂ p (fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ)) ∧
      hardyNorm T o σ₂ p (fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ)) = 1 := by
  have hfun : ⇑(invWeightFun T hT o σ₂ hσ₂ hp) = fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ) := by
    ext x
    exact invWeightFun_apply T hT o σ₂ hσ₂ hp x
  rw [← hfun, ← norm_def]
  exact ⟨mem_hardy (invWeightFun T hT o σ₂ hσ₂ hp), norm_invWeightFun T hT o σ₂ hσ₂ hp⟩

/-- Whenever $1 / \sigma_1$ is unbounded above on $V$ and $0 < p \le \infty$, the multiplication
operator $M_{1/\sigma_2} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ is unbounded. -/
theorem not_isBoundedHardyOp_mul_invWeight_of_not_bddAbove {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p)
    (hunb : ¬ BddAbove (Set.range fun x : V ↦ 1 / σ₁ x)) :
    ¬ IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (mulMap (fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ))) := by
  rw [isBoundedHardyOp_mul_iff hp, memWeightedTreeHardy_top_iff]
  intro hbdd
  apply hunb
  have hfun : (fun x : V ↦ σ₂ x * ‖((1 : ℂ) / (σ₂ x : ℂ)) / (σ₁ x : ℂ)‖) =
      fun x : V ↦ 1 / σ₁ x := by
    ext x
    have hpos₁ := hσ₁.pos x
    have hpos₂ := hσ₂.pos x
    rw [norm_div, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hpos₁.le, Real.norm_of_nonneg hpos₂.le]
    field_simp [hpos₁.ne', hpos₂.ne']
  rwa [hfun] at hbdd

private theorem weightedComp_invWeight_const_eq {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (o : V) {σ₂ : V → ℝ} (hσ₂ : IsWeight σ₂) {p : ℝ≥0∞} (hp : 0 < p)
    (y : V) (f : V → ℂ) :
    weightedCompMap (fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ)) (fun _ : V ↦ y) f =
      ⇑(f y • invWeightFun T hT o σ₂ hσ₂ hp) := by
  ext x
  rw [weightedCompMap_apply, coe_smul, Pi.smul_apply, smul_eq_mul, invWeightFun_apply, mul_comm]

/-- On an infinite locally finite tree, for any $y \in V$ and $0 < p \le \infty$, the weighted
composition operator with constant self-map $\varphi \equiv y$ and symbol $\psi = 1 / \sigma_2$
has exact Hardy norm $\|W_{\psi,\varphi}(f)\|_{\sigma_2,p} = \|f(y)\|$. -/
theorem hardyNorm_weightedComp_invWeight_const {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    [Infinite V] (hT : T.IsTree) (o : V) {σ₂ : V → ℝ} (hσ₂ : IsWeight σ₂) {p : ℝ≥0∞}
    (hp : 0 < p) (y : V) (f : V → ℂ) :
    hardyNorm T o σ₂ p
        (weightedCompMap (fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ)) (fun _ : V ↦ y) f) = ‖f y‖ := by
  rw [weightedComp_invWeight_const_eq hT o hσ₂ hp y f, ← norm_def, norm_smul' hp,
    norm_invWeightFun T hT o σ₂ hσ₂ hp, mul_one]

/-- On an infinite locally finite tree, for any fixed vertex $y \in V$ and $0 < p \le \infty$, the
rank-one weighted composition operator $W_{1/\sigma_2, \mathrm{const}_y} :
\mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ is bounded. -/
theorem isBoundedHardyOp_weightedComp_invWeight_const {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) (y : V) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
      (weightedCompMap (fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ)) (fun _ : V ↦ y)) := by
  rw [isBoundedHardyOp_iff_exists_bound hp hp]
  refine ⟨fun f ↦ ?_, (levelCard T o (T.dist o y) : ℝ) ^ (1 / p.toReal) / σ₁ y,
    div_nonneg (by positivity) (hσ₁.nonneg y), fun f ↦ ?_⟩
  · rw [weightedComp_invWeight_const_eq hT o hσ₂ hp y ⇑f]
    exact mem_hardy (f y • invWeightFun T hT o σ₂ hσ₂ hp)
  · rw [hardyNorm_weightedComp_invWeight_const hT o hσ₂ hp y ⇑f]
    exact norm_apply_le hp f y

/-- On an infinite locally finite tree, for any fixed vertex $y \in V$ and $0 < p \le \infty$, the
weighted composition operator $W_{1/\sigma_2, \mathrm{const}_y} : \mathbb{T}_{\sigma_1,p} \to
\mathbb{T}_{\sigma_2,p}$ is compact. -/
theorem isCompactHardyOp_weightedComp_invWeight_const {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) (y : V) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
      (weightedCompMap (fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ)) (fun _ : V ↦ y)) := by
  have hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
      (weightedCompMap (fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ)) (fun _ : V ↦ y)) :=
    isBoundedHardyOp_weightedComp_invWeight_const hp y
  rw [isCompactHardyOp_iff_of_isBounded hW,
    isCompactOperator_weightedComp_iff_tendsto_zero hp hp hW]
  intro u _ hpt
  have hnorm_eq : (fun n : ℕ ↦ ‖hW.clm (u n)‖) = fun n : ℕ ↦ ‖u n y‖ := by
    ext n
    rw [norm_def, hW.coe_clm_apply, hardyNorm_weightedComp_invWeight_const hT o hσ₂ hp y ⇑(u n)]
  rw [hnorm_eq]
  simpa using (hpt y).norm

/-- On an infinite locally finite tree, whenever $1 / \sigma_1$ is unbounded above and
$0 < p \le \infty$, choosing $\varphi \equiv y$ and $\psi = 1 / \sigma_2$ yields a compact
operator $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ while $M_\psi$
is unbounded. -/
theorem compact_weightedComp_unbounded_mul_of_not_bddAbove {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp : 0 < p) (y : V)
    (hunb : ¬ BddAbove (Set.range fun x : V ↦ 1 / σ₁ x)) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
        (weightedCompMap (fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ)) (fun _ : V ↦ y)) ∧
      ¬ IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
        (mulMap (fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ))) :=
  ⟨isCompactHardyOp_weightedComp_invWeight_const hp y,
    not_isBoundedHardyOp_mul_invWeight_of_not_bddAbove hp hunb⟩

/-- Concrete specialization on any infinite locally finite tree with $\sigma_1(x) = 1 / (|x| + 1)$,
arbitrary positive weight $\sigma_2$, constant map $\varphi \equiv y$, and $\psi = 1 / \sigma_2$:
$W_{\psi,\varphi}$ is compact while $M_\psi$ is unbounded for every $0 < p \le \infty$. -/
theorem compact_weightedComp_unbounded_mul_invDistWeight {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] [Infinite V] (hT : T.IsTree) (o : V) {σ₂ : V → ℝ} (hσ₂ : IsWeight σ₂)
    {p : ℝ≥0∞} (hp : 0 < p) (y : V) :
    IsCompactHardyOp T hT o
        (invDistWeight T o) (isWeight_invDistWeight T o) p σ₂ hσ₂ p
        (weightedCompMap (fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ)) (fun _ : V ↦ y)) ∧
      ¬ IsBoundedHardyOp T hT o
        (invDistWeight T o) (isWeight_invDistWeight T o) p σ₂ hσ₂ p
        (mulMap (fun x : V ↦ (1 : ℂ) / (σ₂ x : ℂ))) :=
  compact_weightedComp_unbounded_mul_of_not_bddAbove hp y (not_bddAbove_one_div_invDistWeight hT o)

/-! ### Compact $W_{\psi,\varphi}$ with both $M_\psi$ and $C_\varphi$ unbounded -/

/-- Symbol supported on odd-level vertices of a chosen sphere ray $x_n \in D_n$, taking the value
$1 / \sigma_2(v)$ when $\mathrm{dist}_T(o, v)$ is odd and $v = x_{\mathrm{dist}_T(o, v)}$, and $0$
otherwise. -/
noncomputable def oddRayInvWeightSymbol {V : Type*} (T : SimpleGraph V) (o : V)
    (σ₂ : V → ℝ) (x_ray : ℕ → V) (v : V) : ℂ :=
  by
    classical
    exact if Odd (T.dist o v) ∧ v = x_ray (T.dist o v) then (1 : ℂ) / (σ₂ v : ℂ) else 0

/-- Equivalence between the odd-distance ray support condition and the odd-index parametrization
$v = x_{2k - 1}$ with $k \ge 1$. -/
theorem odd_dist_and_eq_ray_iff {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    {o : V} {x_ray : ℕ → V} (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (v : V) :
    Odd (T.dist o v) ∧ v = x_ray (T.dist o v) ↔ ∃ k : ℕ, 1 ≤ k ∧ v = x_ray (2 * k - 1) := by
  constructor
  · rintro ⟨⟨m, hm⟩, hv⟩
    have h2 : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
    exact ⟨m + 1, Nat.le_add_left 1 m, by rw [hv, hm, h2]⟩
  · rintro ⟨k, hk, rfl⟩
    have hd : T.dist o (x_ray (2 * k - 1)) = 2 * k - 1 :=
      (mem_levelSphere hT o (2 * k - 1)).mp (hx (2 * k - 1))
    exact ⟨⟨k - 1, by omega⟩, by rw [hd]⟩

/-- Evaluation of `oddRayInvWeightSymbol` at $v = x_{2k - 1}$ ($k \ge 1$). -/
theorem oddRayInvWeightSymbol_of_exists {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o : V} (σ₂ : V → ℝ) {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) {v : V}
    (hv : ∃ k : ℕ, 1 ≤ k ∧ v = x_ray (2 * k - 1)) :
    oddRayInvWeightSymbol T o σ₂ x_ray v = (1 : ℂ) / (σ₂ v : ℂ) := by
  classical
  have hcond := (odd_dist_and_eq_ray_iff hT hx v).mpr hv
  dsimp only [oddRayInvWeightSymbol]
  exact ite_eq_left hcond

/-- Vanishing of `oddRayInvWeightSymbol` off $\{x_{2k - 1} \mid k \ge 1\}$. -/
theorem oddRayInvWeightSymbol_of_not_exists {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o : V} (σ₂ : V → ℝ) {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) {v : V}
    (hv : ¬ ∃ k : ℕ, 1 ≤ k ∧ v = x_ray (2 * k - 1)) :
    oddRayInvWeightSymbol T o σ₂ x_ray v = 0 := by
  classical
  have hcond : ¬ (Odd (T.dist o v) ∧ v = x_ray (T.dist o v)) :=
    mt (odd_dist_and_eq_ray_iff hT hx v).mp hv
  dsimp only [oddRayInvWeightSymbol]
  exact ite_eq_right hcond

/-- Self-map collapsing every even sphere $D_{2k}$ onto the ray vertex $x_{2k}$ and every odd
sphere onto the root $o$. -/
noncomputable def evenRayCollapse {V : Type*} (T : SimpleGraph V) (o : V) (x_ray : ℕ → V)
    (v : V) : V :=
  by
    classical
    exact if Even (T.dist o v) then x_ray (T.dist o v) else o

/-- Evaluation of `evenRayCollapse` at vertices of even distance from the root. -/
theorem evenRayCollapse_of_even {V : Type*} (T : SimpleGraph V) (o : V) (x_ray : ℕ → V)
    {v : V} (hv : Even (T.dist o v)) :
    evenRayCollapse T o x_ray v = x_ray (T.dist o v) := by
  classical
  dsimp only [evenRayCollapse]
  exact ite_eq_left hv

/-- Evaluation of `evenRayCollapse` at vertices of odd distance from the root. -/
theorem evenRayCollapse_of_odd {V : Type*} (T : SimpleGraph V) (o : V) (x_ray : ℕ → V)
    {v : V} (hv : Odd (T.dist o v)) :
    evenRayCollapse T o x_ray v = o := by
  classical
  have hne : ¬ Even (T.dist o v) := Nat.not_even_iff_odd.mpr hv
  dsimp only [evenRayCollapse]
  exact ite_eq_right hne

/-- Ray-supported test function taking value $c_n^{1/p} / \sigma_1(x_n)$ at $v = x_n$ and $0$ off
the sphere ray $\{x_n\}_{n \in \mathbb{N}}$. -/
noncomputable def rayNormalizedFun {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ₁ : V → ℝ) (p : ℝ≥0∞) (x_ray : ℕ → V) (v : V) : ℂ :=
  by
    classical
    exact if v = x_ray (T.dist o v) then
      (((levelCard T o (T.dist o v) : ℝ) ^ (1 / p.toReal) / σ₁ v : ℝ) : ℂ)
    else 0

private theorem rayNormalizedFun_apply_ray {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o : V} (σ₁ : V → ℝ) (p : ℝ≥0∞) {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (n : ℕ) :
    rayNormalizedFun T o σ₁ p x_ray (x_ray n) =
      (((levelCard T o n : ℝ) ^ (1 / p.toReal) / σ₁ (x_ray n) : ℝ) : ℂ) := by
  classical
  have hd : T.dist o (x_ray n) = n := (mem_levelSphere hT o n).mp (hx n)
  dsimp only [rayNormalizedFun]
  rw [hd, ite_eq_left rfl]

private theorem rayNormalizedFun_apply_of_ne {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o : V} (σ₁ : V → ℝ) (p : ℝ≥0∞) {x_ray : ℕ → V}
    {n : ℕ} {v : V} (hv : v ∈ levelSphere T o n) (hne : v ≠ x_ray n) :
    rayNormalizedFun T o σ₁ p x_ray v = 0 := by
  classical
  have hd : T.dist o v = n := (mem_levelSphere hT o n).mp hv
  dsimp only [rayNormalizedFun]
  rw [hd, ite_eq_right hne]

private theorem levelMean_rayNormalizedFun {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o : V} {σ₁ : V → ℝ} (hσ₁ : IsWeight σ₁) {p : ℝ≥0∞}
    (hp0 : 0 < p) (hp_top : p ≠ ∞) {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (n : ℕ) :
    levelMean T o σ₁ p.toReal n (rayNormalizedFun T o σ₁ p x_ray) = 1 := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have hc_pos : 0 < (levelCard T o n : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨x_ray n, hx n⟩
  have hcr_nn : 0 ≤ (levelCard T o n : ℝ) ^ (1 / p.toReal) := by positivity
  have hpos := hσ₁.pos (x_ray n)
  have hsum : (∑ v ∈ levelSphere T o n,
      σ₁ v ^ p.toReal * ‖rayNormalizedFun T o σ₁ p x_ray v‖ ^ p.toReal) = levelCard T o n := by
    rw [Finset.sum_eq_single (x_ray n)]
    · rw [rayNormalizedFun_apply_ray hT σ₁ p hx n, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hcr_nn hpos.le),
        ← Real.mul_rpow hpos.le (div_nonneg hcr_nn hpos.le), mul_div_cancel₀ _ hpos.ne',
        ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hpr.ne', Real.rpow_one]
    · intro v hv hne
      rw [rayNormalizedFun_apply_of_ne hT σ₁ p hv hne, norm_zero, Real.zero_rpow hpr.ne', mul_zero]
    · intro hnot
      exact absurd (hx n) hnot
  rw [levelMean_def, hsum, one_div_mul_cancel hc_pos.ne', Real.one_rpow]

/-- For $0 < p < \infty$, `rayNormalizedFun` belongs to $\mathbb{T}_{\sigma_1,p}$ with unit Hardy
norm $\|f\|_{\sigma_1,p} = 1$. -/
theorem mem_and_hardyNorm_rayNormalizedFun {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o : V} {σ₁ : V → ℝ} (hσ₁ : IsWeight σ₁) {p : ℝ≥0∞}
    (hp0 : 0 < p) (hp_top : p ≠ ∞) {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    MemWeightedTreeHardy T o σ₁ p (rayNormalizedFun T o σ₁ p x_ray) ∧
      hardyNorm T o σ₁ p (rayNormalizedFun T o σ₁ p x_ray) = 1 := by
  refine ⟨(memWeightedTreeHardy_iff_bddAbove T o σ₁ hp0.ne' hp_top).mpr
    ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; rw [levelMean_rayNormalizedFun hT hσ₁ hp0 hp_top hx n]⟩,
    ?_⟩
  rw [hardyNorm_of_ne_zero_of_ne_top T o σ₁ hp0.ne' hp_top]
  simp_rw [levelMean_rayNormalizedFun hT hσ₁ hp0 hp_top hx]
  exact ciSup_const

/-- Whenever $\sigma_1(x_n) \to 0$ along a sphere ray $x_n \in D_n$ and $0 < p \le \infty$, the
multiplication operator $M_\psi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ with
$\psi = \mathrm{oddRayInvWeightSymbol}$ is unbounded. -/
theorem not_isBoundedHardyOp_mul_oddRayInvWeightSymbol {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp0 : 0 < p) {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hσ₁_tend : Tendsto (fun n : ℕ ↦ σ₁ (x_ray n)) atTop (𝓝 0)) :
    ¬ IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
      (mulMap (oddRayInvWeightSymbol T o σ₂ x_ray)) := by
  rw [isBoundedHardyOp_mul_iff hp0, memWeightedTreeHardy_top_iff]
  rintro ⟨M, hM⟩
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  rw [Metric.tendsto_atTop] at hσ₁_tend
  obtain ⟨N, hN⟩ := hσ₁_tend (1 / M') (one_div_pos.mpr hM'_pos)
  let m : ℕ := 2 * (N + 1) - 1
  have hm_ge : N ≤ m := by omega
  have hlt := hN m hm_ge
  have hpos₁ := hσ₁.pos (x_ray m)
  have hpos₂ := hσ₂.pos (x_ray m)
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos₁] at hlt
  have hψ : oddRayInvWeightSymbol T o σ₂ x_ray (x_ray m) = (1 : ℂ) / (σ₂ (x_ray m) : ℂ) :=
    oddRayInvWeightSymbol_of_exists hT σ₂ hx ⟨N + 1, Nat.le_add_left 1 N, rfl⟩
  have hval : σ₂ (x_ray m) *
      ‖oddRayInvWeightSymbol T o σ₂ x_ray (x_ray m) / (σ₁ (x_ray m) : ℂ)‖ =
        1 / σ₁ (x_ray m) := by
    rw [hψ, norm_div, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hpos₁.le, Real.norm_of_nonneg hpos₂.le]
    field_simp [hpos₁.ne', hpos₂.ne']
  have hle_M : 1 / σ₁ (x_ray m) ≤ M := hval ▸ hM ⟨x_ray m, rfl⟩
  have hgt_M' : M' < 1 / σ₁ (x_ray m) :=
    (lt_div_iff₀ hpos₁).mpr (((lt_div_iff₀ hM'_pos).mp hlt).trans_eq' (mul_comm _ _))
  have hM_le : M < M' := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
  linarith

/-- On every even sphere $n = 2k$, if $\sum_{x \in D_{2k}} \sigma_2(x)^p \ge 1$, the $\sigma_2$-mean
of $C_\varphi(f)$ for $\varphi = \mathrm{evenRayCollapse}$ and $f = \mathrm{rayNormalizedFun}$ is
at least $1 / \sigma_1(x_{2k})$. -/
theorem one_div_le_levelMean_comp_evenRayCollapse {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o : V} {σ₁ : V → ℝ} (hσ₁ : IsWeight σ₁) {σ₂ : V → ℝ}
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ∞) {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hσ₂_even : ∀ k : ℕ, 1 ≤ ∑ x ∈ levelSphere T o (2 * k), σ₂ x ^ p.toReal) (k : ℕ) :
    1 / σ₁ (x_ray (2 * k)) ≤
      levelMean T o σ₂ p.toReal (2 * k)
        (compMap (evenRayCollapse T o x_ray) (rayNormalizedFun T o σ₁ p x_ray)) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  let n : ℕ := 2 * k
  have hc_pos : 0 < (levelCard T o n : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨x_ray n, hx n⟩
  have hcr_nn : 0 ≤ (levelCard T o n : ℝ) ^ (1 / p.toReal) := by positivity
  have hpos₁ := hσ₁.pos (x_ray n)
  have hterm : ∀ v ∈ levelSphere T o n,
      σ₂ v ^ p.toReal *
        ‖compMap (evenRayCollapse T o x_ray) (rayNormalizedFun T o σ₁ p x_ray) v‖ ^ p.toReal =
      σ₂ v ^ p.toReal * ((levelCard T o n : ℝ) / σ₁ (x_ray n) ^ p.toReal) := by
    intro v hv
    have hdv : T.dist o v = n := (mem_levelSphere hT o n).mp hv
    have hev : Even (T.dist o v) := ⟨k, by rw [hdv]; ring⟩
    rw [compMap_apply, evenRayCollapse_of_even T o x_ray hev, hdv,
      rayNormalizedFun_apply_ray hT σ₁ p hx n, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hcr_nn hpos₁.le),
      Real.div_rpow hcr_nn hpos₁.le, ← Real.rpow_mul hc_pos.le,
      one_div_mul_cancel hpr.ne', Real.rpow_one]
  have hsum_eq : (1 / (levelCard T o n : ℝ)) *
      (∑ v ∈ levelSphere T o n,
        σ₂ v ^ p.toReal *
          ‖compMap (evenRayCollapse T o x_ray) (rayNormalizedFun T o σ₁ p x_ray) v‖ ^ p.toReal) =
      (∑ v ∈ levelSphere T o n, σ₂ v ^ p.toReal) / σ₁ (x_ray n) ^ p.toReal := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    field_simp [hc_pos.ne', (Real.rpow_pos_of_pos hpos₁ p.toReal).ne']
  have hge_rpow : (1 / σ₁ (x_ray n)) ^ p.toReal ≤
      (1 / (levelCard T o n : ℝ)) *
        ∑ v ∈ levelSphere T o n,
          σ₂ v ^ p.toReal *
            ‖compMap (evenRayCollapse T o x_ray)
              (rayNormalizedFun T o σ₁ p x_ray) v‖ ^ p.toReal := by
    rw [hsum_eq, Real.div_rpow zero_le_one hpos₁.le, Real.one_rpow]
    exact div_le_div_of_nonneg_right (hσ₂_even k) (Real.rpow_nonneg hpos₁.le _)
  have hlhs_nn : 0 ≤ (1 / σ₁ (x_ray n)) ^ p.toReal :=
    Real.rpow_nonneg (div_nonneg zero_le_one hpos₁.le) _
  calc
    1 / σ₁ (x_ray n) = ((1 / σ₁ (x_ray n)) ^ p.toReal) ^ (1 / p.toReal) := by
      rw [← Real.rpow_mul (div_nonneg zero_le_one hpos₁.le),
        mul_one_div_cancel hpr.ne', Real.rpow_one]
    _ ≤ levelMean T o σ₂ p.toReal n
          (compMap (evenRayCollapse T o x_ray) (rayNormalizedFun T o σ₁ p x_ray)) := by
      rw [levelMean_def]
      exact Real.rpow_le_rpow hlhs_nn hge_rpow (by positivity)

/-- Under the ray-decay and even-sphere weight hypotheses ($0 < p < \infty$), the image
$C_\varphi(f)$ of `rayNormalizedFun` under `evenRayCollapse` does not belong to
$\mathbb{T}_{\sigma_2,p}$. -/
theorem not_memWeightedTreeHardy_comp_evenRayCollapse {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {o : V} {σ₁ : V → ℝ} (hσ₁ : IsWeight σ₁)
    {σ₂ : V → ℝ} {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {x_ray : ℕ → V} (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hσ₁_tend : Tendsto (fun n : ℕ ↦ σ₁ (x_ray n)) atTop (𝓝 0))
    (hσ₂_even : ∀ k : ℕ, 1 ≤ ∑ x ∈ levelSphere T o (2 * k), σ₂ x ^ p.toReal) :
    ¬ MemWeightedTreeHardy T o σ₂ p
      (compMap (evenRayCollapse T o x_ray) (rayNormalizedFun T o σ₁ p x_ray)) := by
  rw [memWeightedTreeHardy_iff_bddAbove T o σ₂ hp0.ne' hp_top]
  rintro ⟨M, hM⟩
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  rw [Metric.tendsto_atTop] at hσ₁_tend
  obtain ⟨N, hN⟩ := hσ₁_tend (1 / M') (one_div_pos.mpr hM'_pos)
  have hlt := hN (2 * N) (by omega)
  have hpos₁ := hσ₁.pos (x_ray (2 * N))
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos₁] at hlt
  have hle_M : 1 / σ₁ (x_ray (2 * N)) ≤ M :=
    (one_div_le_levelMean_comp_evenRayCollapse hT hσ₁ hp0 hp_top hx hσ₂_even N).trans
      (hM ⟨2 * N, rfl⟩)
  have hgt_M' : M' < 1 / σ₁ (x_ray (2 * N)) :=
    (lt_div_iff₀ hpos₁).mpr (((lt_div_iff₀ hM'_pos).mp hlt).trans_eq' (mul_comm _ _))
  have hM_le : M < M' := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
  linarith

/-- Under the ray-decay and even-sphere weight hypotheses ($0 < p < \infty$), the composition
operator $C_\varphi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ with
$\varphi = \mathrm{evenRayCollapse}$ is unbounded. -/
theorem not_isBoundedHardyOp_comp_evenRayCollapse {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {x_ray : ℕ → V} (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hσ₁_tend : Tendsto (fun n : ℕ ↦ σ₁ (x_ray n)) atTop (𝓝 0))
    (hσ₂_even : ∀ k : ℕ, 1 ≤ ∑ x ∈ levelSphere T o (2 * k), σ₂ x ^ p.toReal) :
    ¬ IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p (compMap (evenRayCollapse T o x_ray)) := by
  intro hC
  have hf_mem := (mem_and_hardyNorm_rayNormalizedFun hT hσ₁ hp0 hp_top hx).1
  let F : WeightedTreeHardy T hT o σ₁ hσ₁ p := ⟨rayNormalizedFun T o σ₁ p x_ray, hf_mem⟩
  have hCF_mem : MemWeightedTreeHardy T o σ₂ p
      (compMap (evenRayCollapse T o x_ray) (rayNormalizedFun T o σ₁ p x_ray)) :=
    (isBoundedHardyOp_iff_exists_bound hp0 hp0).mp hC |>.1 F
  exact not_memWeightedTreeHardy_comp_evenRayCollapse hT hσ₁ hp0 hp_top hx hσ₁_tend hσ₂_even
    hCF_mem

private theorem levelMean_weightedComp_oddRay_evenCollapse_le {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {o : V} {σ₂ : V → ℝ} (hσ₂ : IsWeight σ₂)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ∞) {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (f : V → ℂ) (n : ℕ) :
    levelMean T o σ₂ p.toReal n
      (weightedCompMap (oddRayInvWeightSymbol T o σ₂ x_ray) (evenRayCollapse T o x_ray) f) ≤
        ‖f o‖ := by
  classical
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  rcases Nat.even_or_odd n with hev | hodd
  · have hsum0 : (∑ v ∈ levelSphere T o n,
        σ₂ v ^ p.toReal *
          ‖weightedCompMap (oddRayInvWeightSymbol T o σ₂ x_ray)
            (evenRayCollapse T o x_ray) f v‖ ^ p.toReal) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hdv : T.dist o v = n := (mem_levelSphere hT o n).mp hv
      have hnot_odd : ¬ Odd (T.dist o v) := by rw [hdv]; exact Nat.not_odd_iff_even.mpr hev
      have hψ0 : oddRayInvWeightSymbol T o σ₂ x_ray v = 0 := by
        dsimp only [oddRayInvWeightSymbol]
        exact ite_eq_right fun h ↦ hnot_odd h.1
      rw [weightedCompMap_apply, hψ0, zero_mul, norm_zero, Real.zero_rpow hpr.ne', mul_zero]
    rw [levelMean_def, hsum0, mul_zero, Real.zero_rpow (one_div_ne_zero hpr.ne')]
    exact norm_nonneg (f o)
  · have hc_ge_one : (1 : ℝ) ≤ (levelCard T o n : ℝ) := by
      have : 1 ≤ levelCard T o n := by
        rw [levelCard_def]
        exact Finset.card_pos.mpr ⟨x_ray n, hx n⟩
      exact_mod_cast this
    have hc_pos : 0 < (levelCard T o n : ℝ) := zero_lt_one.trans_le hc_ge_one
    have hsum : (∑ v ∈ levelSphere T o n,
        σ₂ v ^ p.toReal *
          ‖weightedCompMap (oddRayInvWeightSymbol T o σ₂ x_ray)
            (evenRayCollapse T o x_ray) f v‖ ^ p.toReal) = ‖f o‖ ^ p.toReal := by
      rw [Finset.sum_eq_single (x_ray n)]
      · have hd : T.dist o (x_ray n) = n := (mem_levelSphere hT o n).mp (hx n)
        have hodd_d : Odd (T.dist o (x_ray n)) := by rw [hd]; exact hodd
        have hψ : oddRayInvWeightSymbol T o σ₂ x_ray (x_ray n) =
            (1 : ℂ) / (σ₂ (x_ray n) : ℂ) := by
          dsimp only [oddRayInvWeightSymbol]
          exact ite_eq_left ⟨hodd_d, by rw [hd]⟩
        have hφ : evenRayCollapse T o x_ray (x_ray n) = o :=
          evenRayCollapse_of_odd T o x_ray hodd_d
        have hpos₂ := hσ₂.pos (x_ray n)
        rw [← Real.mul_rpow hpos₂.le (norm_nonneg _), weightedCompMap_apply, hψ, hφ, norm_mul,
          norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hpos₂.le]
        congr 1
        field_simp [hpos₂.ne']
      · intro v hv hne
        have hdv : T.dist o v = n := (mem_levelSphere hT o n).mp hv
        have hψ0 : oddRayInvWeightSymbol T o σ₂ x_ray v = 0 := by
          dsimp only [oddRayInvWeightSymbol]
          rw [hdv]
          exact ite_eq_right fun h ↦ hne h.2
        rw [weightedCompMap_apply, hψ0, zero_mul, norm_zero, Real.zero_rpow hpr.ne', mul_zero]
      · intro hnot
        exact absurd (hx n) hnot
    have hle_rpow : (1 / (levelCard T o n : ℝ)) * ‖f o‖ ^ p.toReal ≤ ‖f o‖ ^ p.toReal := by
      have hdiv_le : 1 / (levelCard T o n : ℝ) ≤ 1 :=
        (div_le_one hc_pos).mpr hc_ge_one
      calc
        (1 / (levelCard T o n : ℝ)) * ‖f o‖ ^ p.toReal
          ≤ 1 * ‖f o‖ ^ p.toReal :=
            mul_le_mul_of_nonneg_right hdiv_le (Real.rpow_nonneg (norm_nonneg _) _)
        _ = ‖f o‖ ^ p.toReal := one_mul _
    calc
      levelMean T o σ₂ p.toReal n
          (weightedCompMap (oddRayInvWeightSymbol T o σ₂ x_ray) (evenRayCollapse T o x_ray) f)
        = ((1 / (levelCard T o n : ℝ)) * ‖f o‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [levelMean_def, hsum]
      _ ≤ (‖f o‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow
            (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
            hle_rpow (by positivity)
      _ = ‖f o‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpr.ne', Real.rpow_one]

/-- Pointwise-at-root Hardy norm bound
$\|W_{\psi,\varphi}(f)\|_{\sigma_2,p} \le \|f(o)\|$ ($0 < p < \infty$) for
$\psi = \mathrm{oddRayInvWeightSymbol}$ and $\varphi = \mathrm{evenRayCollapse}$. -/
theorem hardyNorm_weightedComp_oddRay_evenCollapse_le {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {o : V} {σ₂ : V → ℝ} (hσ₂ : IsWeight σ₂)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ∞) {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (f : V → ℂ) :
    MemWeightedTreeHardy T o σ₂ p
        (weightedCompMap (oddRayInvWeightSymbol T o σ₂ x_ray) (evenRayCollapse T o x_ray) f) ∧
      hardyNorm T o σ₂ p
        (weightedCompMap (oddRayInvWeightSymbol T o σ₂ x_ray) (evenRayCollapse T o x_ray) f) ≤
          ‖f o‖ := by
  refine ⟨(memWeightedTreeHardy_iff_bddAbove T o σ₂ hp0.ne' hp_top).mpr
    ⟨‖f o‖, by
      rintro _ ⟨n, rfl⟩
      exact levelMean_weightedComp_oddRay_evenCollapse_le hT hσ₂ hp0 hp_top hx f n⟩, ?_⟩
  rw [hardyNorm_of_ne_zero_of_ne_top T o σ₂ hp0.ne' hp_top]
  exact ciSup_le (levelMean_weightedComp_oddRay_evenCollapse_le hT hσ₂ hp0 hp_top hx f)

/-- For $0 < p < \infty$, the weighted composition operator $W_{\psi,\varphi} :
\mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ with
$\psi = \mathrm{oddRayInvWeightSymbol}$ and $\varphi = \mathrm{evenRayCollapse}$ is bounded. -/
theorem isBoundedHardyOp_weightedComp_oddRay_evenCollapse {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {x_ray : ℕ → V} (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
      (weightedCompMap (oddRayInvWeightSymbol T o σ₂ x_ray) (evenRayCollapse T o x_ray)) := by
  rw [isBoundedHardyOp_iff_exists_bound hp0 hp0]
  refine ⟨fun f ↦ (hardyNorm_weightedComp_oddRay_evenCollapse_le hT hσ₂ hp0 hp_top hx ⇑f).1,
    1 / σ₁ o, div_nonneg zero_le_one (hσ₁.nonneg o), fun f ↦ ?_⟩
  have hroot : ‖f o‖ ≤ 1 / σ₁ o * ‖f‖ := by
    simpa using norm_apply_le hp0 f o
  exact (hardyNorm_weightedComp_oddRay_evenCollapse_le hT hσ₂ hp0 hp_top hx ⇑f).2.trans hroot

/-- For $0 < p < \infty$, the weighted composition operator $W_{\psi,\varphi} :
\mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ with
$\psi = \mathrm{oddRayInvWeightSymbol}$ and $\varphi = \mathrm{evenRayCollapse}$ is compact. -/
theorem isCompactHardyOp_weightedComp_oddRay_evenCollapse {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {x_ray : ℕ → V} (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
      (weightedCompMap (oddRayInvWeightSymbol T o σ₂ x_ray) (evenRayCollapse T o x_ray)) := by
  have hW := isBoundedHardyOp_weightedComp_oddRay_evenCollapse
    (hT := hT) (hσ₁ := hσ₁) (hσ₂ := hσ₂) hp0 hp_top hx
  rw [isCompactHardyOp_iff_of_isBounded hW,
    isCompactOperator_weightedComp_iff_tendsto_zero hp0 hp0 hW]
  intro u _ hpt
  refine squeeze_zero (fun n ↦ norm_nonneg' (hW.clm (u n))) (fun n ↦ ?_)
    (by simpa using (hpt o).norm)
  rw [norm_def, hW.coe_clm_apply]
  exact (hardyNorm_weightedComp_oddRay_evenCollapse_le hT hσ₂ hp0 hp_top hx ⇑(u n)).2

/-- Full three-part weighted separation ($0 < p < \infty$): given a sphere ray $x_n \in D_n$ along
which $\sigma_1(x_n) \to 0$ and a weight $\sigma_2$ satisfying
$\sum_{x \in D_{2k}} \sigma_2(x)^p \ge 1$ for every $k \in \mathbb{N}$, the weighted composition
operator $W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,p}$ is compact
whereas both $M_\psi$ and $C_\varphi$ are unbounded. -/
theorem compact_weightedComp_unbounded_mul_and_comp {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {hT : T.IsTree} {o : V} {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁}
    {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {p : ℝ≥0∞} (hp0 : 0 < p) (hp_top : p ≠ ∞)
    {x_ray : ℕ → V} (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hσ₁_tend : Tendsto (fun n : ℕ ↦ σ₁ (x_ray n)) atTop (𝓝 0))
    (hσ₂_even : ∀ k : ℕ, 1 ≤ ∑ x ∈ levelSphere T o (2 * k), σ₂ x ^ p.toReal) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
        (weightedCompMap (oddRayInvWeightSymbol T o σ₂ x_ray) (evenRayCollapse T o x_ray)) ∧
      ¬ IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
        (mulMap (oddRayInvWeightSymbol T o σ₂ x_ray)) ∧
      ¬ IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ p
        (compMap (evenRayCollapse T o x_ray)) :=
  ⟨isCompactHardyOp_weightedComp_oddRay_evenCollapse (hσ₁ := hσ₁) (hσ₂ := hσ₂) hp0 hp_top hx,
    not_isBoundedHardyOp_mul_oddRayInvWeightSymbol hp0 hx hσ₁_tend,
    not_isBoundedHardyOp_comp_evenRayCollapse hp0 hp_top hx hσ₁_tend hσ₂_even⟩

/-! ### Concrete realizations on the infinite rooted binary tree `(binaryTreeGraph, [])` -/

/-- Concrete witness on `(binaryTreeGraph, [])` (`0 < p ≤ ∞`): $W_{\psi,\mathrm{id}}$ is compact
while $C_{\mathrm{id}}$ is unbounded between $\mathbb{T}_{|x|+1,p}$ and
$\mathbb{T}_{(|x|+1)^2,p}$. -/
theorem binaryTree_compact_weightedComp_unbounded_comp {p : ℝ≥0∞} (hp : 0 < p) :
    IsCompactHardyOp binaryTreeGraph isTree_binaryTreeGraph []
        (linearDistWeight binaryTreeGraph []) (isWeight_linearDistWeight binaryTreeGraph []) p
        (sqDistWeight binaryTreeGraph []) (isWeight_sqDistWeight binaryTreeGraph []) p
        (weightedCompMap
          (radialDecayRatioSymbol binaryTreeGraph []
            (linearDistWeight binaryTreeGraph []) (sqDistWeight binaryTreeGraph [])) id) ∧
      ¬ IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph []
        (linearDistWeight binaryTreeGraph []) (isWeight_linearDistWeight binaryTreeGraph []) p
        (sqDistWeight binaryTreeGraph []) (isWeight_sqDistWeight binaryTreeGraph []) p
        (compMap id) :=
  compact_weightedComp_unbounded_comp_distWeights isTree_binaryTreeGraph [] hp

/-- Concrete witness on `(binaryTreeGraph, [])` (`0 < p ≤ ∞`): $W_{1, \mathrm{const}_{[]}}$ is
compact while $M_1$ is unbounded from $\mathbb{T}_{1/(|x|+1),p}$ to $\mathbb{T}_{1,p}$. -/
theorem binaryTree_compact_weightedComp_unbounded_mul {p : ℝ≥0∞} (hp : 0 < p) :
    IsCompactHardyOp binaryTreeGraph isTree_binaryTreeGraph []
        (invDistWeight binaryTreeGraph []) (isWeight_invDistWeight binaryTreeGraph []) p
        (1 : List Bool → ℝ) isWeight_one p
        (weightedCompMap (fun x : List Bool ↦ (1 : ℂ) / ((1 : List Bool → ℝ) x : ℂ))
          (fun _ : List Bool ↦ ([] : List Bool))) ∧
      ¬ IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph []
        (invDistWeight binaryTreeGraph []) (isWeight_invDistWeight binaryTreeGraph []) p
        (1 : List Bool → ℝ) isWeight_one p
        (mulMap (fun x : List Bool ↦ (1 : ℂ) / ((1 : List Bool → ℝ) x : ℂ))) :=
  compact_weightedComp_unbounded_mul_invDistWeight isTree_binaryTreeGraph [] isWeight_one hp []

/-- Concrete witness on `(binaryTreeGraph, [])` (`0 < p < ∞`): with
$\sigma_1(x) = 1 / (|x| + 1)$, $\sigma_2 \equiv 1$, and geodesic ray `binaryTreeRay`,
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{1,p}$ is compact while both $M_\psi$
and $C_\varphi$ are unbounded. -/
theorem binaryTree_compact_weightedComp_unbounded_mul_and_comp {p : ℝ≥0∞}
    (hp0 : 0 < p) (hp_top : p ≠ ∞) :
    IsCompactHardyOp binaryTreeGraph isTree_binaryTreeGraph []
        (invDistWeight binaryTreeGraph []) (isWeight_invDistWeight binaryTreeGraph []) p
        (1 : List Bool → ℝ) isWeight_one p
        (weightedCompMap
          (oddRayInvWeightSymbol binaryTreeGraph [] (1 : List Bool → ℝ) binaryTreeRay)
          (evenRayCollapse binaryTreeGraph [] binaryTreeRay)) ∧
      ¬ IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph []
        (invDistWeight binaryTreeGraph []) (isWeight_invDistWeight binaryTreeGraph []) p
        (1 : List Bool → ℝ) isWeight_one p
        (mulMap (oddRayInvWeightSymbol binaryTreeGraph [] (1 : List Bool → ℝ) binaryTreeRay)) ∧
      ¬ IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph []
        (invDistWeight binaryTreeGraph []) (isWeight_invDistWeight binaryTreeGraph []) p
        (1 : List Bool → ℝ) isWeight_one p
        (compMap (evenRayCollapse binaryTreeGraph [] binaryTreeRay)) := by
  refine compact_weightedComp_unbounded_mul_and_comp hp0 hp_top mem_levelSphere_binaryTreeRay
    (tendsto_invDistWeight_along_ray isTree_binaryTreeGraph mem_levelSphere_binaryTreeRay)
    (fun k ↦ ?_)
  have hcard : 1 ≤ (levelSphere binaryTreeGraph [] (2 * k)).card :=
    Finset.card_pos.mpr ⟨binaryTreeRay (2 * k), mem_levelSphere_binaryTreeRay (2 * k)⟩
  simpa using (Nat.one_le_cast.mpr hcard :
    (1 : ℝ) ≤ ((levelSphere binaryTreeGraph [] (2 * k)).card : ℝ))

/-- The parent-shift map `List.tail` on `(binaryTreeGraph, [])` induces a surjective,
non-injective, non-identity isometric weighted composition operator on $\mathbb{T}_{1,\infty}$. -/
theorem binaryTree_exists_nonIdentity_isometry_top_top :
    (∃ hW : IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph []
        (1 : List Bool → ℝ) isWeight_one ∞
        (1 : List Bool → ℝ) isWeight_one ∞
        (weightedCompMap (1 : List Bool → ℂ) List.tail),
      Isometry hW.clm) ∧
      Function.Surjective (List.tail : List Bool → List Bool) ∧
      ¬ Function.Injective (List.tail : List Bool → List Bool) ∧
      (List.tail : List Bool → List Bool) ≠ id := by
  have hsurj : Function.Surjective (List.tail : List Bool → List Bool) :=
    fun y ↦ ⟨true :: y, rfl⟩
  have hnot_inj : ¬ Function.Injective (List.tail : List Bool → List Bool) := by
    intro hinj
    have h : ([true] : List Bool) = [false] := hinj rfl
    cases h
  have hne_id : (List.tail : List Bool → List Bool) ≠ id := by
    intro heq
    have h := congrFun heq [true]
    simp at h
  refine ⟨?_, hsurj, hnot_inj, hne_id⟩
  rw [exists_isometry_weightedComp_top_top_iff]
  refine ⟨hsurj, fun y ↦ ⟨1, ?_⟩, fun y ↦ ?_⟩
  · rintro _ ⟨_, rfl⟩
    simp
  · have : Nonempty {x : List Bool // x.tail = y} := ⟨⟨true :: y, rfl⟩⟩
    simp

end Papers.arxiv_2112_08323
