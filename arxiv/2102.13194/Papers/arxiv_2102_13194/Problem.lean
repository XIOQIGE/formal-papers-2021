/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Shambhavi Singh, Xianfu
   Wang, "Finding best approximation pairs for two intersections of closed convex sets",
   arXiv:2102.13194, https://arxiv.org/abs/2102.13194. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Best Approximation Pairs and Product-Space Reformulations

This module formalizes the standing Hilbert-space framework, orthogonal projection operators onto
nonempty closed convex sets, closed-form halfspace projections, and the product-space reformulations
of the best approximation pair problem from Sections 1 and 2 of Bauschke, Singh, and Wang,
*Finding best approximation pairs for two intersections of closed convex sets* (`arXiv:2102.13194`).

## Main declarations

* `Papers.«arxiv-2102.13194».indicatorEReal`: extended-real indicator function $\iota_C$ of a set.
* `Papers.«arxiv-2102.13194».convexProj`: orthogonal projector $P_C = \mathrm{prox}_{\iota_C}$
  onto a closed convex set $C$ in a real Hilbert space.
* `Papers.«arxiv-2102.13194».halfspaceSet`, `Papers.«arxiv-2102.13194».halfspaceProj`, and
  `Papers.«arxiv-2102.13194».convexProj_halfspaceSet`: closed-form projection onto a halfspace.
* `Papers.«arxiv-2102.13194».prodSet` and `Papers.«arxiv-2102.13194».convexProj_prodSet`: product
  constraint sets $C_i = A_i \times B_i$ in the Hilbert product
  $X = \mathrm{WithLp}\,2\,(Y \times Y)$ and componentwise product projection
  $P_{A \times B}(x, y) = (P_A(x), P_B(y))$.
* `Papers.«arxiv-2102.13194».IsBestApproxPair` and
  `Papers.«arxiv-2102.13194».exists_isBestApproxPair`: best approximation pairs for two nonempty
  closed convex sets and existence when one set is bounded in finite dimensions.
* `Papers.«arxiv-2102.13194».pairObj`, `Papers.«arxiv-2102.13194».indicatorObj`, and
  `Papers.«arxiv-2102.13194».penalizedObj`: product objective $h(x, y) = \alpha \|x - y\|^p$,
  equivalence with the best approximation pair problem, convexity, global minimizer set,
  Fréchet differentiability for $p > 1$, and indicator / distance-penalized objectives.

## Source correspondence

Read against `arxiv_final.tex` (`arXiv:2102.13194`):

* Section 1 (`\label{e:P}`, `\label{e:halfspace}`, lines 637–752): `indicatorEReal`, `convexProj`,
  `convexProj_eq_proximalMap`, `halfspaceSet`, `halfspaceProj`, `convexProj_halfspaceSet`,
  `IsBestApproxPair`, `exists_isBestApproxPair`.
* Section 2 (`\label{sec:model}`, `\label{e:210121a}`, `\label{e:210121aL}`, lines 754–803):
  `prodSet`, `convexProj_prodSet`, `pairObj`, `isBestApproxPair_iff_isMinOn_pairObj`,
  `convexOn_pairObj`, `isMinOn_pairObj_iff_eq`, `differentiable_pairObj`,
  `indicatorObj`, `isBestApproxPair_iff_isMinOn_indicatorObj`, `penalizedObj`.

## Formalization notes

None for Sections 1 and 2; see `README.md#formalization-notes` for a subscript typo in
Section 3.3.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2102_13194

/-! ### Indicator functions and orthogonal projection onto closed convex sets -/

section Indicator

variable {H : Type*}

/-- The extended-real indicator function $\iota_C : H \to \overline{\mathbb{R}}$ taking value
`0` on `C` and `⊤` outside `C`. -/
def indicatorEReal (C : Set H) (x : H) : EReal := by
  classical exact if x ∈ C then 0 else ⊤

/-- Definitional unfolding of `indicatorEReal`. -/
theorem indicatorEReal_def (C : Set H) (x : H) :
    indicatorEReal C x = by classical exact if x ∈ C then 0 else ⊤ := by
  unfold indicatorEReal
  rfl

/-- Evaluation of `indicatorEReal` at a member of `C`. -/
@[simp] theorem indicatorEReal_of_mem {C : Set H} {x : H} (hx : x ∈ C) :
    indicatorEReal C x = 0 := by
  classical
  unfold indicatorEReal
  split_ifs
  rfl

/-- Evaluation of `indicatorEReal` outside `C`. -/
@[simp] theorem indicatorEReal_of_notMem {C : Set H} {x : H} (hx : x ∉ C) :
    indicatorEReal C x = ⊤ := by
  classical
  unfold indicatorEReal
  split_ifs
  rfl

/-- `indicatorEReal C x` is never `⊥`. -/
@[simp] theorem indicatorEReal_ne_bot (C : Set H) (x : H) : indicatorEReal C x ≠ ⊥ := by
  by_cases hx : x ∈ C <;> simp [hx]

/-- `indicatorEReal C x ≠ ⊤` if and only if `x ∈ C`. -/
@[simp] theorem indicatorEReal_ne_top_iff {C : Set H} {x : H} :
    indicatorEReal C x ≠ ⊤ ↔ x ∈ C := by
  by_cases hx : x ∈ C <;> simp [hx]

/-- `indicatorEReal C` is proper when `C` is nonempty. -/
theorem isProper_indicatorEReal {C : Set H} (hC : C.Nonempty) :
    TauCeti.IsProper (indicatorEReal C) := by
  obtain ⟨x₀, hx₀⟩ := hC
  exact TauCeti.isProper_iff.mpr ⟨indicatorEReal_ne_bot C, x₀, by simp [hx₀]⟩

/-- The epigraph of `indicatorEReal C` is convex when `C` is convex. -/
theorem convex_epigraph_indicatorEReal [AddCommMonoid H] [Module ℝ H] {C : Set H}
    (hC : Convex ℝ C) :
    Convex ℝ {p : H × ℝ | indicatorEReal C p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq] at hp hq ⊢
  have hpC : p.1 ∈ C := by
    by_contra h
    simp [h] at hp
  have hqC : q.1 ∈ C := by
    by_contra h
    simp [h] at hq
  have hpqC : a • p.1 + b • q.1 ∈ C := hC hpC hqC ha hb hab
  simp only [Prod.smul_fst, Prod.fst_add, indicatorEReal_of_mem hpqC, Prod.smul_snd, Prod.snd_add]
  simp only [indicatorEReal_of_mem hpC, EReal.coe_nonneg] at hp
  simp only [indicatorEReal_of_mem hqC, EReal.coe_nonneg] at hq
  exact EReal.coe_nonneg.mpr (add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq))

/-- `indicatorEReal C` is lower semicontinuous when `C` is closed. -/
theorem lowerSemicontinuous_indicatorEReal [TopologicalSpace H] {C : Set H} (hC : IsClosed C) :
    LowerSemicontinuous (indicatorEReal C) := by
  intro x y hy
  by_cases hx : x ∈ C
  · simp only [indicatorEReal_of_mem hx] at hy
    filter_upwards with z
    by_cases hz : z ∈ C
    · rw [indicatorEReal_of_mem hz]
      exact hy
    · rw [indicatorEReal_of_notMem hz]
      exact lt_of_lt_of_le hy le_top
  · filter_upwards [hC.isOpen_compl.mem_nhds hx] with z hz
    simp only [mem_compl_iff] at hz
    rw [indicatorEReal_of_notMem hz]
    exact lt_of_lt_of_le hy le_top

end Indicator

section ConvexProjection

variable {H : Type*} [NormedAddCommGroup H]

/-- The orthogonal projection operator $P_C : H \to H$ defined via the proximal mapping
$\mathrm{prox}_{\iota_C}$ of the extended-real indicator function. -/
def convexProj (C : Set H) (x : H) : H :=
  TauCeti.proximalMap (indicatorEReal C) 1 x

/-- Definitional identity $P_C = \mathrm{prox}_{\iota_C}$. -/
theorem convexProj_eq_proximalMap (C : Set H) (x : H) :
    convexProj C x = TauCeti.proximalMap (indicatorEReal C) 1 x := by
  unfold convexProj
  rfl

section CompleteProj

variable [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a nonempty closed convex set `C`, `convexProj C x` lies in `C`. -/
theorem convexProj_mem {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) : convexProj C x ∈ C := by
  have hmem := TauCeti.proximalMap_mem_moreauYosidaResolvent
    (isProper_indicatorEReal hne) (convex_epigraph_indicatorEReal hconv)
    (lowerSemicontinuous_indicatorEReal hclosed) zero_lt_one x
  rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
    (isProper_indicatorEReal hne) (convex_epigraph_indicatorEReal hconv) zero_lt_one] at hmem
  exact indicatorEReal_ne_top_iff.mp (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hmem)

/-- Variational inequality characterizing `convexProj C x`:
$\langle x - P_C(x), y - P_C(x) \rangle \le 0$ for every $y \in C$. -/
theorem inner_sub_convexProj_nonpos {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    ⟪x - convexProj C x, y - convexProj C x⟫_ℝ ≤ 0 := by
  have hmem := TauCeti.proximalMap_mem_moreauYosidaResolvent
    (isProper_indicatorEReal hne) (convex_epigraph_indicatorEReal hconv)
    (lowerSemicontinuous_indicatorEReal hclosed) zero_lt_one x
  rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
    (isProper_indicatorEReal hne) (convex_epigraph_indicatorEReal hconv) zero_lt_one] at hmem
  have hpC : convexProj C x ∈ C := convexProj_mem hne hclosed hconv x
  have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hmem y
  rw [← convexProj_eq_proximalMap] at hle
  simp only [indicatorEReal_of_mem hpC, indicatorEReal_of_mem hy,
    zero_add, NNReal.coe_one, inv_one, one_smul, innerₗ_apply_apply] at hle
  rw [real_inner_comm]
  exact EReal.coe_nonpos.mp hle

/-- Characterization of `convexProj C x` by membership in `C` and the obtuse-angle inequality. -/
theorem eq_convexProj_iff {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x p : H} :
    p = convexProj C x ↔ p ∈ C ∧ ∀ y ∈ C, ⟪x - p, y - p⟫_ℝ ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨convexProj_mem hne hclosed hconv x,
      fun y hy ↦ inner_sub_convexProj_nonpos hne hclosed hconv x hy⟩
  · rintro ⟨hpC, hinner⟩
    rw [convexProj_eq_proximalMap, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      (isProper_indicatorEReal hne) (convex_epigraph_indicatorEReal hconv)
      (lowerSemicontinuous_indicatorEReal hclosed) zero_lt_one,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
        (isProper_indicatorEReal hne) (convex_epigraph_indicatorEReal hconv) zero_lt_one,
      TauCeti.mem_subdifferential_iff]
    refine ⟨indicatorEReal_ne_bot C p, by simp [hpC], fun z ↦ ?_⟩
    by_cases hz : z ∈ C
    · simp only [indicatorEReal_of_mem hpC, indicatorEReal_of_mem hz, zero_add, NNReal.coe_one,
        inv_one, one_smul, innerₗ_apply_apply]
      rw [real_inner_comm]
      exact EReal.coe_nonpos.mpr (hinner z hz)
    · simp [hz]

/-- `convexProj C x` minimizes `‖x - y‖` over all `y ∈ C`. -/
theorem norm_sub_convexProj_le {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    ‖x - convexProj C x‖ ≤ ‖x - y‖ := by
  have h1 : ⟪x - convexProj C x, y - convexProj C x⟫_ℝ ≤ 0 :=
    inner_sub_convexProj_nonpos hne hclosed hconv x hy
  have hsq : ‖x - convexProj C x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hid : ‖x - y‖ ^ 2 = ‖(x - convexProj C x) - (y - convexProj C x)‖ ^ 2 := by
      congr 2
      abel
    have hexp := norm_sub_sq_real (x - convexProj C x) (y - convexProj C x)
    have hnonneg : 0 ≤ ‖y - convexProj C x‖ ^ 2 := sq_nonneg _
    linarith
  nlinarith [norm_nonneg (x - convexProj C x), norm_nonneg (x - y)]

/-- `convexProj C` is nonexpansive (`1`-Lipschitz). -/
theorem lipschitzWith_convexProj {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) : LipschitzWith 1 (convexProj C) :=
  TauCeti.lipschitzWith_proximalMap (isProper_indicatorEReal hne)
    (convex_epigraph_indicatorEReal hconv) (lowerSemicontinuous_indicatorEReal hclosed) zero_lt_one

/-- `convexProj C x = x` if and only if `x ∈ C`. -/
theorem convexProj_eq_self_iff {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) {x : H} : convexProj C x = x ↔ x ∈ C := by
  constructor
  · intro h
    rw [← h]
    exact convexProj_mem hne hclosed hconv x
  · intro hx
    symm
    exact (eq_convexProj_iff hne hclosed hconv).mpr ⟨hx, fun y _ ↦ by simp⟩

/-- Distance to `C` equals `‖x - convexProj C x‖`. -/
theorem infDist_eq_norm_sub_convexProj {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : H) : Metric.infDist x C = ‖x - convexProj C x‖ := by
  have : Nonempty C := hne.to_subtype
  refine le_antisymm ?_ ?_
  · calc Metric.infDist x C ≤ dist x (convexProj C x) :=
          Metric.infDist_le_dist_of_mem (convexProj_mem hne hclosed hconv x)
      _ = ‖x - convexProj C x‖ := dist_eq_norm x (convexProj C x)
  · rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun y ↦ ?_
    rw [dist_eq_norm]
    exact norm_sub_convexProj_le hne hclosed hconv x y.2

end CompleteProj

/-! ### Halfspace projection formula -/

section Halfspace

variable [InnerProductSpace ℝ H]

/-- Closed halfspace $\{x \in H \mid \langle a, x \rangle \le \alpha\}$. -/
def halfspaceSet (a : H) (α : ℝ) : Set H :=
  {x : H | ⟪a, x⟫_ℝ ≤ α}

/-- Membership characterization of `halfspaceSet`. -/
@[simp] theorem mem_halfspaceSet_iff {a x : H} {α : ℝ} :
    x ∈ halfspaceSet a α ↔ ⟪a, x⟫_ℝ ≤ α := Iff.rfl

/-- Closed-form projection onto the halfspace $\{x \mid \langle a, x \rangle \le \alpha\}$:
$x - \frac{\max\{0, \langle a, x \rangle - \alpha\}}{\|a\|^2} a$. -/
def halfspaceProj (a : H) (α : ℝ) (x : H) : H :=
  x - (max 0 (⟪a, x⟫_ℝ - α) / ‖a‖ ^ 2) • a

/-- Definitional unfolding of `halfspaceProj`. -/
theorem halfspaceProj_def (a : H) (α : ℝ) (x : H) :
    halfspaceProj a α x = x - (max 0 (⟪a, x⟫_ℝ - α) / ‖a‖ ^ 2) • a := by
  unfold halfspaceProj
  rfl

/-- `halfspaceSet a α` is closed. -/
theorem isClosed_halfspaceSet (a : H) (α : ℝ) : IsClosed (halfspaceSet a α) :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- `halfspaceSet a α` is convex. -/
theorem convex_halfspaceSet (a : H) (α : ℝ) : Convex ℝ (halfspaceSet a α) := by
  intro x hx y hy u v hu hv huv
  simp only [mem_halfspaceSet_iff] at hx hy ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc u * ⟪a, x⟫_ℝ + v * ⟪a, y⟫_ℝ ≤ u * α + v * α :=
        add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _ = (u + v) * α := by ring
    _ = α := by rw [huv, one_mul]

/-- `halfspaceSet a α` is nonempty whenever `a ≠ 0`. -/
theorem nonempty_halfspaceSet {a : H} (ha : a ≠ 0) (α : ℝ) : (halfspaceSet a α).Nonempty := by
  refine ⟨(α / ‖a‖ ^ 2) • a, ?_⟩
  have hnorm : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  simp only [mem_halfspaceSet_iff, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [div_mul_cancel₀ _ hnorm]

/-- Closed-form halfspace projection theorem: for `a ≠ 0`,
`convexProj (halfspaceSet a α) x = halfspaceProj a α x`. -/
theorem convexProj_halfspaceSet [CompleteSpace H] {a : H} (ha : a ≠ 0) (α : ℝ) (x : H) :
    convexProj (halfspaceSet a α) x = halfspaceProj a α x := by
  symm
  rw [eq_convexProj_iff (nonempty_halfspaceSet ha α) (isClosed_halfspaceSet a α)
    (convex_halfspaceSet a α)]
  have hnorm : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hnorm_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  set t : ℝ := max 0 (⟪a, x⟫_ℝ - α) / ‖a‖ ^ 2
  have ht_nonneg : 0 ≤ t := div_nonneg (le_max_left _ _) (le_of_lt hnorm_pos)
  refine ⟨?_, ?_⟩
  · simp only [mem_halfspaceSet_iff, halfspaceProj_def, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    change ⟪a, x⟫_ℝ - t * ‖a‖ ^ 2 ≤ α
    rw [div_mul_cancel₀ _ hnorm]
    have hmax : ⟪a, x⟫_ℝ - α ≤ max 0 (⟪a, x⟫_ℝ - α) := le_max_right _ _
    linarith
  · intro y hy
    simp only [mem_halfspaceSet_iff] at hy
    have hdiff : x - halfspaceProj a α x = t • a := by
      simp [halfspaceProj_def, t]
    rw [hdiff, inner_smul_left, RCLike.conj_to_real, inner_sub_right, halfspaceProj_def,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    change t * (⟪a, y⟫_ℝ - (⟪a, x⟫_ℝ - t * ‖a‖ ^ 2)) ≤ 0
    rw [div_mul_cancel₀ _ hnorm]
    by_cases hle : ⟪a, x⟫_ℝ ≤ α
    · have ht0 : t = 0 := by
        simp [t, max_eq_left (sub_nonpos.mpr hle)]
      simp [ht0]
    · push Not at hle
      have hmax : max 0 (⟪a, x⟫_ℝ - α) = ⟪a, x⟫_ℝ - α :=
        max_eq_right (sub_nonneg.mpr (le_of_lt hle))
      rw [hmax]
      have hsub : ⟪a, y⟫_ℝ - (⟪a, x⟫_ℝ - (⟪a, x⟫_ℝ - α)) = ⟪a, y⟫_ℝ - α := by ring
      rw [hsub]
      exact mul_nonpos_of_nonneg_of_nonpos ht_nonneg (sub_nonpos.mpr hy)

end Halfspace

end ConvexProjection

/-! ### Product Hilbert space and best approximation pairs -/

section ProductSets

variable {Y : Type*}

/-- Product constraint subset $A \times B$ embedded in the Hilbert product
$X = \mathrm{WithLp}\,2\,(Y \times Y)$. -/
def prodSet (A B : Set Y) : Set (WithLp 2 (Y × Y)) :=
  {z : WithLp 2 (Y × Y) | z.ofLp.1 ∈ A ∧ z.ofLp.2 ∈ B}

/-- Membership characterization of `prodSet`. -/
@[simp] theorem mem_prodSet_iff {A B : Set Y} {z : WithLp 2 (Y × Y)} :
    z ∈ prodSet A B ↔ z.ofLp.1 ∈ A ∧ z.ofLp.2 ∈ B := Iff.rfl

/-- `prodSet A B` is nonempty when `A` and `B` are nonempty. -/
theorem nonempty_prodSet {A B : Set Y} (hA : A.Nonempty) (hB : B.Nonempty) :
    (prodSet A B).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact ⟨WithLp.toLp 2 (a, b), ha, hb⟩

/-- Intersection of product sets equals the product of the intersections:
$\bigcap_{i \in I} (A_i \times B_i) = (\bigcap_{i \in I} A_i) \times (\bigcap_{i \in I} B_i)$. -/
theorem iInter_prodSet {ι : Type*} (A B : ι → Set Y) :
    (⋂ i, prodSet (A i) (B i)) = prodSet (⋂ i, A i) (⋂ i, B i) := by
  ext z
  simp [prodSet, forall_and]

/-- `prodSet A B` is closed when `A` and `B` are closed. -/
theorem isClosed_prodSet [NormedAddCommGroup Y] {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (prodSet A B) := by
  have hlip : LipschitzWith 1 (fun z : WithLp 2 (Y × Y) ↦ z.ofLp) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z w
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      max_le_iff]
    have hsq : ‖z - w‖ ^ 2 = ‖z.ofLp.1 - w.ofLp.1‖ ^ 2 + ‖z.ofLp.2 - w.ofLp.2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (z - w)
    exact ⟨by nlinarith [sq_nonneg ‖z.ofLp.2 - w.ofLp.2‖, norm_nonneg (z - w),
        norm_nonneg (z.ofLp.1 - w.ofLp.1)],
      by nlinarith [sq_nonneg ‖z.ofLp.1 - w.ofLp.1‖, norm_nonneg (z - w),
        norm_nonneg (z.ofLp.2 - w.ofLp.2)]⟩
  have heq : prodSet A B = (fun z : WithLp 2 (Y × Y) ↦ z.ofLp) ⁻¹' (A ×ˢ B) := rfl
  rw [heq]
  exact (hA.prod hB).preimage hlip.continuous

/-- `prodSet A B` is convex when `A` and `B` are convex. -/
theorem convex_prodSet [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A B : Set Y} (hA : Convex ℝ A)
    (hB : Convex ℝ B) :
    Convex ℝ (prodSet A B) := by
  intro x hx y hy u v hu hv huv
  exact ⟨hA hx.1 hy.1 hu hv huv, hB hx.2 hy.2 hu hv huv⟩

end ProductSets

section ProductModel

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Componentwise projection formula onto a product of nonempty closed convex sets:
$P_{A \times B}(x, y) = (P_A(x), P_B(y))$. -/
theorem convexProj_prodSet [CompleteSpace Y] {A B : Set Y} (hAne : A.Nonempty)
    (hAclosed : IsClosed A) (hAconv : Convex ℝ A) (hBne : B.Nonempty) (hBclosed : IsClosed B)
    (hBconv : Convex ℝ B) (z : WithLp 2 (Y × Y)) :
    convexProj (prodSet A B) z =
      WithLp.toLp 2 (convexProj A z.ofLp.1, convexProj B z.ofLp.2) := by
  symm
  rw [eq_convexProj_iff (nonempty_prodSet hAne hBne) (isClosed_prodSet hAclosed hBclosed)
    (convex_prodSet hAconv hBconv)]
  refine ⟨⟨convexProj_mem hAne hAclosed hAconv z.ofLp.1,
      convexProj_mem hBne hBclosed hBconv z.ofLp.2⟩,
    fun w hw ↦ ?_⟩
  rw [WithLp.prod_inner_apply]
  have h1 := inner_sub_convexProj_nonpos hAne hAclosed hAconv z.ofLp.1 hw.1
  have h2 := inner_sub_convexProj_nonpos hBne hBclosed hBconv z.ofLp.2 hw.2
  exact add_nonpos h1 h2

end ProductModel

section BestApprox

variable {Y : Type*} [NormedAddCommGroup Y]

/-- A pair `(ā, b̄) ∈ A × B` is a *best approximation pair* for `(A, B)` if
`‖ā - b̄‖ ≤ ‖a - b‖` for all `a ∈ A` and `b ∈ B`. -/
def IsBestApproxPair (A B : Set Y) (p : Y × Y) : Prop :=
  p.1 ∈ A ∧ p.2 ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, ‖p.1 - p.2‖ ≤ ‖a - b‖

/-- Definitional unfolding of `IsBestApproxPair`. -/
theorem isBestApproxPair_def (A B : Set Y) (p : Y × Y) :
    IsBestApproxPair A B p = (p.1 ∈ A ∧ p.2 ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, ‖p.1 - p.2‖ ≤ ‖a - b‖) := by
  unfold IsBestApproxPair
  rfl

/-- Logical equivalence characterizing `IsBestApproxPair`. -/
@[simp] theorem isBestApproxPair_iff {A B : Set Y} {p : Y × Y} :
    IsBestApproxPair A B p ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, ‖p.1 - p.2‖ ≤ ‖a - b‖ := by
  unfold IsBestApproxPair
  exact Iff.rfl

/-- Characterization of `IsBestApproxPair` via the infimum of `‖a - b‖` over `A × B`. -/
theorem isBestApproxPair_iff_norm_eq_sInf {A B : Set Y} (hA : A.Nonempty) (hB : B.Nonempty)
    {p : Y × Y} :
    IsBestApproxPair A B p ↔
      p.1 ∈ A ∧ p.2 ∈ B ∧ ‖p.1 - p.2‖ = sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, r = ‖a - b‖} := by
  let S : Set ℝ := {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, r = ‖a - b‖}
  have hSne : S.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact ⟨‖a - b‖, a, ha, b, hb, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro r ⟨a, _, b, _, rfl⟩; exact norm_nonneg _⟩
  constructor
  · rintro ⟨hpA, hpB, hmin⟩
    refine ⟨hpA, hpB, le_antisymm ?_ ?_⟩
    · exact le_csInf hSne (by rintro r ⟨a, ha, b, hb, rfl⟩; exact hmin a ha b hb)
    · exact csInf_le hSbdd ⟨p.1, hpA, p.2, hpB, rfl⟩
  · rintro ⟨hpA, hpB, heq⟩
    refine ⟨hpA, hpB, fun a ha b hb ↦ ?_⟩
    rw [heq]
    exact csInf_le hSbdd ⟨a, ha, b, hb, rfl⟩

/-- Existence of a best approximation pair for two nonempty closed subsets of a
finite-dimensional normed space when one of the sets is bounded. -/
theorem exists_isBestApproxPair [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {A B : Set Y}
    (hAne : A.Nonempty) (hAclosed : IsClosed A) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBclosed : IsClosed B) :
    ∃ p : Y × Y, IsBestApproxPair A B p := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  have hAcompact : IsCompact A := Metric.isCompact_of_isClosed_isBounded hAclosed hAbdd
  obtain ⟨M, hM⟩ := hAbdd.subset_closedBall a₀
  set R₀ : ℝ := ‖a₀ - b₀‖
  set R : ℝ := R₀ + max M 0 + R₀
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ R₀ := norm_nonneg _
    linarith
  let K : Set (Y × Y) := A ×ˢ (B ∩ Metric.closedBall b₀ R)
  have hK_compact : IsCompact K :=
    hAcompact.prod ((isCompact_closedBall b₀ R).inter_left hBclosed)
  have hb₀R : b₀ ∈ Metric.closedBall b₀ R := Metric.mem_closedBall_self hR_nonneg
  have hK_ne : K.Nonempty := ⟨(a₀, b₀), ha₀, hb₀, hb₀R⟩
  have hcont : Continuous (fun p : Y × Y ↦ ‖p.1 - p.2‖) :=
    (continuous_fst.sub continuous_snd).norm
  obtain ⟨p, hpK, hpmin⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
  rw [isMinOn_iff] at hpmin
  refine ⟨p, hpK.1, hpK.2.1, fun a ha b hb ↦ ?_⟩
  by_cases habK : (a, b) ∈ K
  · exact hpmin (a, b) habK
  · have hp0 : ‖p.1 - p.2‖ ≤ R₀ := hpmin (a₀, b₀) ⟨ha₀, hb₀, hb₀R⟩
    have haM : ‖a - a₀‖ ≤ max M 0 := by
      have h1 : dist a a₀ ≤ M := Metric.mem_closedBall.mp (hM ha)
      rw [dist_eq_norm] at h1
      exact le_trans h1 (le_max_left _ _)
    have hgt : R₀ < ‖a - b‖ := by
      by_contra hle
      push Not at hle
      have hbR : b ∈ Metric.closedBall b₀ R := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖b - b₀‖ = ‖(b - a) + (a - a₀) + (a₀ - b₀)‖ := by congr 1; abel
          _ ≤ ‖(b - a) + (a - a₀)‖ + ‖a₀ - b₀‖ := norm_add_le _ _
          _ ≤ ‖b - a‖ + ‖a - a₀‖ + ‖a₀ - b₀‖ := by
              linarith [norm_add_le (b - a) (a - a₀)]
          _ = ‖a - b‖ + ‖a - a₀‖ + R₀ := by rw [norm_sub_rev]
          _ ≤ R₀ + max M 0 + R₀ := by linarith
      exact habK ⟨ha, hb, hbR⟩
    exact le_trans hp0 (le_of_lt hgt)

/-! ### Product objective $h(x, y) = \alpha \|x - y\|^p$ and reformulations (Section 2) -/

/-- Product objective function $h(x, y) = \alpha \|x - y\|^p$ on
$X = \mathrm{WithLp}\,2\,(Y \times Y)$. -/
def pairObj (p α : ℝ) (z : WithLp 2 (Y × Y)) : ℝ :=
  α * ‖z.ofLp.1 - z.ofLp.2‖ ^ p

/-- Definitional unfolding of `pairObj`. -/
theorem pairObj_def (p α : ℝ) (z : WithLp 2 (Y × Y)) :
    pairObj p α z = α * ‖z.ofLp.1 - z.ofLp.2‖ ^ p := by
  unfold pairObj
  rfl

/-- Minimizing `pairObj p α` (`α > 0`, `1 ≤ p`) on `prodSet A B` is equivalent to finding a
best approximation pair for `(A, B)`. -/
theorem isBestApproxPair_iff_isMinOn_pairObj {A B : Set Y} {p α : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    {a b : Y} :
    IsBestApproxPair A B (a, b) ↔
      a ∈ A ∧ b ∈ B ∧ IsMinOn (pairObj p α) (prodSet A B) (WithLp.toLp 2 (a, b)) := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  rw [isMinOn_iff]
  constructor
  · rintro ⟨ha, hb, hmin⟩
    refine ⟨ha, hb, fun z hz ↦ ?_⟩
    simp only [pairObj_def]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg (a - b)) (hmin z.ofLp.1 hz.1 z.ofLp.2 hz.2) hp0)
      (le_of_lt hα)
  · rintro ⟨ha, hb, hmin⟩
    refine ⟨ha, hb, fun x hx y hy ↦ ?_⟩
    have hle := hmin (WithLp.toLp 2 (x, y)) ⟨hx, hy⟩
    simp only [pairObj_def] at hle
    have hrpow : ‖a - b‖ ^ p ≤ ‖x - y‖ ^ p := le_of_mul_le_mul_left hle hα
    by_contra hlt
    push Not at hlt
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    exact not_lt_of_ge hrpow (Real.rpow_lt_rpow (norm_nonneg (x - y)) hlt hp_pos)

/-- `pairObj p α` is convex on `Set.univ` for `0 ≤ α` and `1 ≤ p`. -/
theorem convexOn_pairObj [NormedSpace ℝ Y] {p α : ℝ} (hα : 0 ≤ α) (hp : 1 ≤ p) :
    ConvexOn ℝ (Set.univ : Set (WithLp 2 (Y × Y))) (pairObj p α) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [pairObj_def, smul_eq_mul]
  have hsub : (a • x + b • y).ofLp.1 - (a • x + b • y).ofLp.2 =
      a • (x.ofLp.1 - x.ofLp.2) + b • (y.ofLp.1 - y.ofLp.2) := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd]
    module
  rw [hsub]
  have hnorm_le :
      ‖a • (x.ofLp.1 - x.ofLp.2) + b • (y.ofLp.1 - y.ofLp.2)‖ ≤
        a * ‖x.ofLp.1 - x.ofLp.2‖ + b * ‖y.ofLp.1 - y.ofLp.2‖ := by
    calc ‖a • (x.ofLp.1 - x.ofLp.2) + b • (y.ofLp.1 - y.ofLp.2)‖
        ≤ ‖a • (x.ofLp.1 - x.ofLp.2)‖ + ‖b • (y.ofLp.1 - y.ofLp.2)‖ := norm_add_le _ _
      _ = a * ‖x.ofLp.1 - x.ofLp.2‖ + b * ‖y.ofLp.1 - y.ofLp.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hrpow_conv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) :=
    convexOn_rpow hp
  have h1 : ‖a • (x.ofLp.1 - x.ofLp.2) + b • (y.ofLp.1 - y.ofLp.2)‖ ^ p ≤
      (a * ‖x.ofLp.1 - x.ofLp.2‖ + b * ‖y.ofLp.1 - y.ofLp.2‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg (a • (x.ofLp.1 - x.ofLp.2) + b • (y.ofLp.1 - y.ofLp.2)))
      hnorm_le (le_trans zero_le_one hp)
  have h2 : (a * ‖x.ofLp.1 - x.ofLp.2‖ + b * ‖y.ofLp.1 - y.ofLp.2‖) ^ p ≤
      a * ‖x.ofLp.1 - x.ofLp.2‖ ^ p + b * ‖y.ofLp.1 - y.ofLp.2‖ ^ p :=
    hrpow_conv.2 (mem_Ici.mpr (norm_nonneg (x.ofLp.1 - x.ofLp.2)))
      (mem_Ici.mpr (norm_nonneg (y.ofLp.1 - y.ofLp.2))) ha hb hab
  calc α * ‖a • (x.ofLp.1 - x.ofLp.2) + b • (y.ofLp.1 - y.ofLp.2)‖ ^ p
      ≤ α * (a * ‖x.ofLp.1 - x.ofLp.2‖ + b * ‖y.ofLp.1 - y.ofLp.2‖) ^ p :=
          mul_le_mul_of_nonneg_left h1 hα
    _ ≤ α * (a * ‖x.ofLp.1 - x.ofLp.2‖ ^ p + b * ‖y.ofLp.1 - y.ofLp.2‖ ^ p) :=
          mul_le_mul_of_nonneg_left h2 hα
    _ = a * (α * ‖x.ofLp.1 - x.ofLp.2‖ ^ p) + b * (α * ‖y.ofLp.1 - y.ofLp.2‖ ^ p) := by ring

/-- When `1 < p`, `pairObj p α` is Fréchet differentiable everywhere on `WithLp 2 (Y × Y)`. -/
theorem differentiable_pairObj [InnerProductSpace ℝ Y] {p α : ℝ} (hp : 1 < p) :
    Differentiable ℝ (pairObj p α : WithLp 2 (Y × Y) → ℝ) := by
  intro z
  let diffLin : WithLp 2 (Y × Y) →ₗ[ℝ] Y :=
    { toFun := fun w ↦ w.ofLp.1 - w.ofLp.2
      map_add' := fun w₁ w₂ ↦ by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]
        abel
      map_smul' := fun c w ↦ by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        module }
  let diffCLM : WithLp 2 (Y × Y) →L[ℝ] Y :=
    diffLin.mkContinuous 2 fun w ↦ by
      have hsq : ‖w‖ ^ 2 = ‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
      have h1 : ‖w.ofLp.1‖ ≤ ‖w‖ := by
        nlinarith [sq_nonneg ‖w.ofLp.2‖, norm_nonneg w, norm_nonneg w.ofLp.1]
      have h2 : ‖w.ofLp.2‖ ≤ ‖w‖ := by
        nlinarith [sq_nonneg ‖w.ofLp.1‖, norm_nonneg w, norm_nonneg w.ofLp.2]
      calc ‖diffLin w‖ = ‖w.ofLp.1 - w.ofLp.2‖ := rfl
        _ ≤ ‖w.ofLp.1‖ + ‖w.ofLp.2‖ := norm_sub_le _ _
        _ ≤ 2 * ‖w‖ := by linarith
  have hnorm_pow : DifferentiableAt ℝ (fun u : Y ↦ ‖u‖ ^ p) (z.ofLp.1 - z.ofLp.2) := by
    by_cases hu : z.ofLp.1 - z.ofLp.2 = 0
    · rw [hu]
      refine HasFDerivAt.differentiableAt (f' := (0 : Y →L[ℝ] ℝ)) ?_
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, norm_zero, Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hp)), sub_zero,
        zero_apply]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      filter_upwards [Metric.ball_mem_nhds (0 : Y)
        (Real.rpow_pos_of_pos hc (1 / (p - 1)))] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      by_cases hh0 : ‖h‖ = 0
      · simp [hh0, ne_of_gt (lt_trans zero_lt_one hp)]
      · have hlt_c : ‖h‖ ^ (p - 1) ≤ c := by
          calc ‖h‖ ^ (p - 1) ≤ (c ^ (1 / (p - 1))) ^ (p - 1) :=
                Real.rpow_le_rpow (norm_nonneg h) (le_of_lt hh) (le_of_lt hp1)
            _ = c := by
                rw [← Real.rpow_mul (le_of_lt hc), one_div_mul_cancel (ne_of_gt hp1), Real.rpow_one]
        calc ‖h‖ ^ p = ‖h‖ ^ (p - 1) * ‖h‖ := by
              rw [← Real.rpow_add_one hh0, sub_add_cancel]
          _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hlt_c (norm_nonneg _)
    · have heq : (fun u : Y ↦ ‖u‖ ^ p) = fun u : Y ↦ (⟪u, u⟫_ℝ) ^ (p / 2) := by
        ext u
        rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖u‖ 2,
          ← Real.rpow_mul (norm_nonneg u)]
        ring_nf
      rw [heq]
      have hinner_diff : DifferentiableAt ℝ (fun u : Y ↦ ⟪u, u⟫_ℝ) (z.ofLp.1 - z.ofLp.2) := by
        set u₀ := z.ofLp.1 - z.ofLp.2
        refine HasFDerivAt.differentiableAt (f' := (2 : ℝ) • innerSL ℝ u₀) ?_
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        have hid : ∀ h : Y,
            ⟪u₀ + h, u₀ + h⟫_ℝ - ⟪u₀, u₀⟫_ℝ - ((2 : ℝ) • innerSL ℝ u₀) h = ‖h‖ ^ 2 := by
          intro h
          simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
            inner_add_left, inner_add_right, real_inner_comm h u₀, real_inner_self_eq_norm_sq]
          ring
        simp_rw [hid]
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : Y) hc] with h hh
        rw [Metric.mem_ball, dist_zero_right] at hh
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right (le_of_lt hh) (norm_nonneg h)
      have hne0 : ⟪z.ofLp.1 - z.ofLp.2, z.ofLp.1 - z.ofLp.2⟫_ℝ ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      exact hinner_diff.rpow_const (Or.inl hne0)
  exact (hnorm_pow.comp z diffCLM.differentiableAt).const_mul α

/-- Global minimizer set of `pairObj p α` (`0 < α`, `1 ≤ p`) is the diagonal
`{(x, x) | x ∈ Y}`, witnessing that `pairObj p α` is not strictly convex when `Nontrivial Y`. -/
theorem isMinOn_pairObj_iff_eq {p α : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (z : WithLp 2 (Y × Y)) :
    IsMinOn (pairObj p α) Set.univ z ↔ z.ofLp.1 = z.ofLp.2 := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [isMinOn_iff]
  constructor
  · intro hmin
    have hle := hmin (WithLp.toLp 2 (z.ofLp.1, z.ofLp.1)) (mem_univ _)
    simp only [pairObj_def, sub_self, norm_zero, Real.zero_rpow (ne_of_gt hp_pos), mul_zero] at hle
    have hrpow_nonpos : ‖z.ofLp.1 - z.ofLp.2‖ ^ p ≤ 0 := nonpos_of_mul_nonpos_right hle hα
    have hnorm0 : ‖z.ofLp.1 - z.ofLp.2‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖z.ofLp.1 - z.ofLp.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      exact not_lt_of_ge hrpow_nonpos (Real.rpow_pos_of_pos hpos p)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · intro heq w _
    simp only [pairObj_def, heq, sub_self, norm_zero, Real.zero_rpow (ne_of_gt hp_pos), mul_zero]
    exact mul_nonneg (le_of_lt hα) (Real.rpow_nonneg (norm_nonneg (w.ofLp.1 - w.ofLp.2)) p)

private theorem ereal_add_ne_bot {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) : x + y ≠ ⊥ := by
  cases x <;> cases y <;> simp at hx hy ⊢

private theorem finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hbot : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ereal_add_ne_bot (hbot a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))

private theorem finset_sum_ereal_eq_top_of_mem {ι : Type*} (s : Finset ι)
    (f : ι → EReal) (hbot : ∀ i ∈ s, f i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) :
    ∑ i ∈ s, f i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi₀
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      rcases Finset.mem_insert.mp hi₀ with rfl | hi₀s
      · rw [htop]
        exact EReal.top_add_of_ne_bot
          (finset_sum_ereal_ne_bot s f fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
      · rw [ih (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)) hi₀s]
        exact EReal.add_top_of_ne_bot (hbot a (Finset.mem_insert_self a s))

/-- Extended-real indicator objective $h(x, y) + \sum_{i \in I} \iota_{C_i}(x, y)$ from
Equation `(2.5)`. -/
def indicatorObj {m : ℕ} (A B : Fin m → Set Y) (p α : ℝ) (z : WithLp 2 (Y × Y)) : EReal :=
  ((pairObj p α z : ℝ) : EReal) + ∑ i : Fin m, indicatorEReal (prodSet (A i) (B i)) z

/-- Minimizing `indicatorObj A B p α` on `Set.univ` (`0 < α`, `1 ≤ p`, nonempty intersections)
is equivalent to finding a best approximation pair for `(⋂ i, A i, ⋂ i, B i)`. -/
theorem isBestApproxPair_iff_isMinOn_indicatorObj {m : ℕ} {A B : Fin m → Set Y}
    (hAne : (⋂ i, A i).Nonempty) (hBne : (⋂ i, B i).Nonempty) {p α : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    {a b : Y} :
    IsBestApproxPair (⋂ i, A i) (⋂ i, B i) (a, b) ↔
      IsMinOn (indicatorObj A B p α) Set.univ (WithLp.toLp 2 (a, b)) := by
  classical
  have hsum_mem : ∀ z : WithLp 2 (Y × Y),
      (∑ i : Fin m, indicatorEReal (prodSet (A i) (B i)) z) =
        if z ∈ prodSet (⋂ i, A i) (⋂ i, B i) then (0 : EReal) else ⊤ := by
    intro z
    by_cases hz : z ∈ prodSet (⋂ i, A i) (⋂ i, B i)
    · split_ifs
      have hzi : ∀ i : Fin m, z ∈ prodSet (A i) (B i) := by
        rw [← iInter_prodSet, mem_iInter] at hz
        exact hz
      simp [hzi]
    · split_ifs
      rw [← iInter_prodSet, mem_iInter, not_forall] at hz
      obtain ⟨i₀, hi₀⟩ := hz
      exact finset_sum_ereal_eq_top_of_mem Finset.univ _
        (fun i _ ↦ indicatorEReal_ne_bot _ _) (Finset.mem_univ i₀) (by simp [hi₀])
  rw [isBestApproxPair_iff_isMinOn_pairObj hα hp, isMinOn_iff]
  constructor
  · rintro ⟨ha, hb, hmin⟩ w _
    have hzC : WithLp.toLp 2 (a, b) ∈ prodSet (⋂ i, A i) (⋂ i, B i) := ⟨ha, hb⟩
    simp only [Set.mem_ofPred, indicatorObj, hsum_mem, hzC, ↓reduceIte, add_zero]
    by_cases hwC : w ∈ prodSet (⋂ i, A i) (⋂ i, B i)
    · simp only [hwC, ↓reduceIte, add_zero]
      exact EReal.coe_le_coe_iff.mpr (hmin w hwC)
    · simp only [hwC, ↓reduceIte, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  · intro hmin
    obtain ⟨a₀, ha₀⟩ := hAne
    obtain ⟨b₀, hb₀⟩ := hBne
    have hz₀C : WithLp.toLp 2 (a₀, b₀) ∈ prodSet (⋂ i, A i) (⋂ i, B i) := ⟨ha₀, hb₀⟩
    have hle₀ := hmin (mem_univ (WithLp.toLp 2 (a₀, b₀)))
    simp only [Set.mem_ofPred, indicatorObj, hsum_mem, hz₀C, ↓reduceIte, add_zero] at hle₀
    have hzC : WithLp.toLp 2 (a, b) ∈ prodSet (⋂ i, A i) (⋂ i, B i) := by
      by_contra hnot
      simp only [hnot, ↓reduceIte, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hle₀
      exact not_le_of_gt (EReal.coe_lt_top _) hle₀
    refine ⟨hzC.1, hzC.2, fun w hwC ↦ ?_⟩
    have hle := hmin (mem_univ w)
    simp only [Set.mem_ofPred, indicatorObj, hsum_mem, hzC, hwC, ↓reduceIte, add_zero] at hle
    exact EReal.coe_le_coe_iff.mp hle

/-- Distance-penalized smooth approximation objective
$h(x, y) + \sum_{i \in I} L \, d_{C_i}(x, y)$ from Equation `(2.6)`. -/
def penalizedObj {m : ℕ} (A B : Fin m → Set Y) (p α L : ℝ) (z : WithLp 2 (Y × Y)) : ℝ :=
  pairObj p α z + ∑ i : Fin m, L * Metric.infDist z (prodSet (A i) (B i))

/-- Definitional unfolding of `penalizedObj`. -/
theorem penalizedObj_def {m : ℕ} (A B : Fin m → Set Y) (p α L : ℝ) (z : WithLp 2 (Y × Y)) :
    penalizedObj A B p α L z =
      pairObj p α z + ∑ i : Fin m, L * Metric.infDist z (prodSet (A i) (B i)) := by
  unfold penalizedObj
  rfl

end BestApprox

end Papers.arxiv_2102_13194
