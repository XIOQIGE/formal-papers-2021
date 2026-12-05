module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Touraj Nikazad and Mahdi Mirzapour,
"A string averaging method based on strictly quasi-nonexpansive operators with generalized
relaxation", arXiv:2104.14832 (v1), https://arxiv.org/abs/2104.14832 (J. Nonlinear Convex
Anal. 22(4), 801-817, 2021). Original paper copyright (c) 2021 Touraj Nikazad and Mahdi
Mirzapour, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_14832.Defs

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convex Subdifferentials, Cyclic and Parallel Block Subgradient Projections

Section 4.2 of Touraj Nikazad and Mahdi Mirzapour, *A string averaging method based on strictly
quasi-nonexpansive operators with generalized relaxation* (`arXiv:2104.14832v1`), formalized
under standard Lean axioms in `namespace Papers.arxiv_2104_14832`: positive-part feasibility
(``, ``), cyclic (``), and parallel block subgradient
projections (``, ``, ``, ``).
-/
@[expose] public section
namespace Papers.arxiv_2104_14832

open Bornology Filter Topology MonotoneOperator
open scoped InnerProductSpace Matrix
/-! ### Convex Subdifferentials and Positive-Part Feasibility Systems -/
section SubdifferentialBridges
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Inner-product characterization of $\partial g(x)$ for $g : H \to \mathbb{R}$. -/
theorem mem_subdifferential_innerₗ_coe_iff {g : H → ℝ} {x ℓ : H} :
    ℓ ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x ↔
      ∀ y : H, ⟪ℓ, y - x⟫_ℝ ≤ g y - g x := by
  rw [TauCeti.mem_subdifferential_coe_iff]; refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]; constructor <;> intro h <;> linarith
/-- Every $g : H \to \mathbb{R}$ with nonempty subdifferential everywhere is convex. -/
theorem convexOn_univ_of_nonempty_subdifferential_innerₗ {g : H → ℝ}
    (hne : ∀ x : H, (TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x).Nonempty) :
    ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : H := a • x + b • y; obtain ⟨ℓ, hℓ⟩ := hne z
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]; exact sub_self z
  have hinner : a * ⟪ℓ, x - z⟫_ℝ + b * ⟪ℓ, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (mem_subdifferential_innerₗ_coe_iff.mp hℓ x) ha,
    mul_le_mul_of_nonneg_left (mem_subdifferential_innerₗ_coe_iff.mp hℓ y) hb,
    show a * g z + b * g z = g z by rw [← add_mul, hab, one_mul]]
/-- Nonemptiness of $\partial g(x)$ in finite dimensions for convex $g : H \to \mathbb{R}$. -/
theorem nonempty_subdifferential_innerₗ [FiniteDimensional ℝ H] {g : H → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (x : H) :
    (TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x).Nonempty := by
  obtain ⟨ℓ, hℓ⟩ := hg.exists_forall_add_inner_le isOpen_univ (Set.mem_univ x)
  refine ⟨ℓ, mem_subdifferential_innerₗ_coe_iff.mpr fun y ↦ ?_⟩
  have hy := hℓ y (Set.mem_univ y); rw [real_inner_comm] at hy; linarith
/-- Existence of a global subgradient selection $\ell(x) \in \partial g(x)$ in finite dimensions. -/
theorem exists_subgradient_selection_innerₗ [FiniteDimensional ℝ H] {g : H → ℝ}
    (hg : ConvexOn ℝ Set.univ g) :
    ∃ ℓ : H → H, ∀ x : H, ℓ x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x := by
  classical choose ℓ hℓ using nonempty_subdifferential_innerₗ hg; exact ⟨ℓ, hℓ⟩
/-- Finite-dimensional subgradient selections map bounded sets to bounded sets. -/
theorem isBounded_image_of_mem_subdifferential_innerₗ [FiniteDimensional ℝ H] {g : H → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {ℓ : H → H}
    (hℓ : ∀ x : H, ℓ x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x)
    {S : Set H} (hS : Bornology.IsBounded S) : Bornology.IsBounded (ℓ '' S) := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hS
  have hepi : Convex ℝ {p : H × ℝ | (g p.1 : EReal) ≤ p.2} := by
    simpa only [Set.mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.mp hg
  have hdom : {z : H | (g z : EReal) ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ EReal.coe_ne_top (g z)
  obtain ⟨R, hR⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hepi
    (fun z ↦ EReal.coe_ne_bot (g z)) (isCompact_closedBall (0 : H) r)
    (by rw [hdom, interior_univ]; exact Set.subset_univ _)
  refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
  rintro _ ⟨x, hxS, rfl⟩; exact hR x (mem_closedBall_zero_iff.mpr (hr x hxS)) (ℓ x) (hℓ x)
/-- In finite dimensions, weak convergence of a sequence implies norm convergence. -/
theorem tendsto_of_tendsto_toWeakSpace_finiteDimensional [FiniteDimensional ℝ H] {u : ℕ → H}
    {a : H} (hu : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H a))) :
    Tendsto u atTop (𝓝 a) := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : H) r)
    (Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.mpr (hr (u k) (Set.mem_range_self k))) hu
end SubdifferentialBridges
section PosPartFun
variable {α : Type*}
/-- Positive-part function $g^+(x) = \max\{0, g(x)\}$. -/
def posPartFun (g : α → ℝ) (x : α) : ℝ := max 0 (g x)
/-- Definitional equality for `posPartFun`. -/
theorem posPartFun_def (g : α → ℝ) : posPartFun g = fun x ↦ max 0 (g x) := rfl
/-- Pointwise evaluation formula for `posPartFun`. -/
@[simp, grind =] theorem posPartFun_apply (g : α → ℝ) (x : α) : posPartFun g x = max 0 (g x) := rfl
/-- Nonnegativity of `posPartFun g x`. -/
theorem posPartFun_nonneg (g : α → ℝ) (x : α) : 0 ≤ posPartFun g x := le_max_left 0 (g x)
/-- Upper bound `g x ≤ posPartFun g x`. -/
theorem le_posPartFun (g : α → ℝ) (x : α) : g x ≤ posPartFun g x := le_max_right 0 (g x)
/-- `posPartFun g x = 0` iff $g(x) \le 0$. -/
@[grind =] theorem posPartFun_eq_zero_iff {g : α → ℝ} {x : α} : posPartFun g x = 0 ↔ g x ≤ 0 :=
  max_eq_left_iff
/-- `0 < posPartFun g x` iff $0 < g(x)$. -/
@[grind =] theorem posPartFun_pos_iff {g : α → ℝ} {x : α} : 0 < posPartFun g x ↔ 0 < g x := by
  simp [posPartFun_apply]
/-- When $0 < g(x)$, `posPartFun g x = g x`. -/
theorem posPartFun_eq_of_pos {g : α → ℝ} {x : α} (hx : 0 < g x) : posPartFun g x = g x :=
  max_eq_right hx.le
/-- Convexity preservation under taking the positive part `posPartFun g`. -/
theorem convexOn_posPartFun {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {g : E → ℝ} (hg : ConvexOn ℝ s g) : ConvexOn ℝ s (posPartFun g) :=
  (convexOn_const (0 : ℝ) hg.1).sup hg
/-- Reformulation of $\{x \mid \forall i,\, g_i(x) \le 0\}$ via $g_i^+(x) = 0$. -/
theorem setOf_forall_le_zero_eq_posPartFun {J : Type*} (g : J → α → ℝ) :
    {x : α | ∀ i : J, g i x ≤ 0} = {x : α | ∀ i : J, posPartFun (g i) x = 0} := by
  ext x; simp only [Set.mem_ofPred_eq, posPartFun_eq_zero_iff]
/-- Block-cover decomposition of $\{x \mid \forall i,\, g_i(x) \le 0\}$ along $B_t$. -/
theorem setOf_forall_le_zero_eq_iInter_blocks {J τ : Type*} {B : τ → Finset J}
    (hcover : ∀ i : J, ∃ t : τ, i ∈ B t) (g : J → α → ℝ) :
    {x : α | ∀ i : J, g i x ≤ 0} = ⋂ t : τ, {x : α | ∀ i ∈ B t, posPartFun (g i) x = 0} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, posPartFun_eq_zero_iff]
  exact ⟨fun hx t i _ ↦ hx i, fun hx i ↦ let ⟨t, hit⟩ := hcover i; hx t i hit⟩
end PosPartFun
section SubgradientSeparation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : H → ℝ}
/-- When $g(x) > 0$, any subgradient of $g$ at $x$ belongs to $\partial g^+(x)$. -/
theorem mem_subdifferential_posPartFun_of_pos {x ℓ : H} (hx : 0 < g x)
    (hℓ : ℓ ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) :
    ℓ ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (posPartFun g w : EReal)) x := by
  rw [mem_subdifferential_innerₗ_coe_iff] at hℓ ⊢
  intro y; rw [posPartFun_eq_of_pos hx]; linarith [hℓ y, le_posPartFun g y]
/-- Separation inequality $\langle \ell, z - x \rangle \le -g^+(x)$ for $g(z) \le 0 < g(x)$. -/
theorem inner_sub_le_neg_posPartFun {x z ℓ : H} (hz : g z ≤ 0) (hx : 0 < g x)
    (hℓ : ℓ ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) :
    ⟪ℓ, z - x⟫_ℝ ≤ -posPartFun g x := by
  have h := mem_subdifferential_innerₗ_coe_iff.mp hℓ z; rw [posPartFun_eq_of_pos hx]; linarith
/-- Strict separation $\langle \ell, z - x \rangle < 0$ for $g(z) \le 0 < g(x)$. -/
theorem inner_sub_lt_zero_of_pos {x z ℓ : H} (hz : g z ≤ 0) (hx : 0 < g x)
    (hℓ : ℓ ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) : ⟪ℓ, z - x⟫_ℝ < 0 :=
  (inner_sub_le_neg_posPartFun hz hx hℓ).trans_lt (neg_lt_zero.mpr (posPartFun_pos_iff.mpr hx))
/-- Non-vanishing of subgradients outside the feasible set. -/
theorem subgradient_ne_zero_of_pos {x z ℓ : H} (hz : g z ≤ 0) (hx : 0 < g x)
    (hℓ : ℓ ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) : ℓ ≠ 0 := fun h0 ↦ by
  have hlt := inner_sub_lt_zero_of_pos hz hx hℓ; rw [h0, inner_zero_left] at hlt
  exact lt_irrefl 0 hlt
/-- Positivity of squared subgradient norm outside the feasible set. -/
theorem norm_subgradient_sq_pos_of_pos {x z ℓ : H} (hz : g z ≤ 0) (hx : 0 < g x)
    (hℓ : ℓ ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) : 0 < ‖ℓ‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (subgradient_ne_zero_of_pos hz hx hℓ))
private lemma div_norm_sq_mul_inner_le {x z ℓ : H} (hz : g z ≤ 0)
    (hℓ : ℓ ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) :
    (posPartFun g x / ‖ℓ‖ ^ 2) * ⟪ℓ, z - x⟫_ℝ ≤ -(posPartFun g x) ^ 2 / ‖ℓ‖ ^ 2 := by
  by_cases hx : g x ≤ 0
  · rw [posPartFun_eq_zero_iff.mpr hx]; simp
  · push Not at hx
    have hpos := div_pos (posPartFun_pos_iff.mpr hx) (norm_subgradient_sq_pos_of_pos hz hx hℓ)
    linarith [mul_le_mul_of_nonneg_left (inner_sub_le_neg_posPartFun hz hx hℓ) hpos.le,
      show (posPartFun g x / ‖ℓ‖ ^ 2) * (-posPartFun g x) = -(posPartFun g x) ^ 2 / ‖ℓ‖ ^ 2 by ring]
private lemma norm_posPartFun_div_smul_sq {x z ℓ : H} (hz : g z ≤ 0)
    (hℓ : ℓ ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) :
    ‖(posPartFun g x / ‖ℓ‖ ^ 2) • ℓ‖ ^ 2 = (posPartFun g x) ^ 2 / ‖ℓ‖ ^ 2 := by
  by_cases hx : g x ≤ 0
  · rw [posPartFun_eq_zero_iff.mpr hx]; simp
  · push Not at hx
    have hne : ‖ℓ‖ ≠ 0 := norm_ne_zero_iff.mpr (subgradient_ne_zero_of_pos hz hx hℓ)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hne]
private lemma nonpos_of_tendsto_toWeakSpace_of_tendsto_posPartFun {x : ℕ → H} {y ℓy : H}
    (hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H y)))
    (hℓy : ℓy ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) y)
    (hpos : Tendsto (fun k ↦ posPartFun g (x k)) atTop (𝓝 0)) : g y ≤ 0 := by
  let f : StrongDual ℝ H := innerSL ℝ ℓy
  have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak) f
  have hinner : Tendsto (fun k ↦ ⟪ℓy, x k - y⟫_ℝ) atTop (𝓝 0) :=
    (by simpa using hf.sub (tendsto_const_nhds (x := f y)) :
      Tendsto (fun k ↦ f (x k) - f y) atTop (𝓝 0)).congr fun k ↦ (inner_sub_right ℓy (x k) y).symm
  have hle : ∀ k : ℕ, g y ≤ posPartFun g (x k) - ⟪ℓy, x k - y⟫_ℝ := fun k ↦ by
    linarith [mem_subdifferential_innerₗ_coe_iff.mp hℓy (x k), le_posPartFun g (x k)]
  exact ge_of_tendsto (by simpa only [sub_zero] using hpos.sub hinner) (Eventually.of_forall hle)
end SubgradientSeparation
/-! ### Cyclic (Single-Function) Subgradient Projection Operator -/
section CyclicSubgradDefs
variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
/-- Cyclic subgradient projection operator $T(x) = x - \mu \frac{g^+(x)}{\|\ell(x)\|^2} \ell(x)$. -/
noncomputable def cyclicSubgradProjOp (μ : ℝ) (g : H → ℝ) (ℓ : H → H) (x : H) : H :=
  x - (μ * (posPartFun g x / ‖ℓ x‖ ^ 2)) • ℓ x
/-- Definitional equality for `cyclicSubgradProjOp`. -/
theorem cyclicSubgradProjOp_def (μ : ℝ) (g : H → ℝ) (ℓ : H → H) :
    cyclicSubgradProjOp μ g ℓ = fun x ↦ x - (μ * (posPartFun g x / ‖ℓ x‖ ^ 2)) • ℓ x := rfl
/-- Pointwise evaluation formula for `cyclicSubgradProjOp`. -/
@[simp, grind =] theorem cyclicSubgradProjOp_apply (μ : ℝ) (g : H → ℝ) (ℓ : H → H) (x : H) :
    cyclicSubgradProjOp μ g ℓ x = x - (μ * (posPartFun g x / ‖ℓ x‖ ^ 2)) • ℓ x := rfl
/-- When $g(x) \le 0$, `cyclicSubgradProjOp μ g ℓ x = x`. -/
theorem cyclicSubgradProjOp_of_nonpos (μ : ℝ) {g : H → ℝ} (ℓ : H → H) {x : H} (hx : g x ≤ 0) :
    cyclicSubgradProjOp μ g ℓ x = x := by
  rw [cyclicSubgradProjOp_apply, posPartFun_eq_zero_iff.mpr hx]; simp
/-- Displacement formula for `cyclicSubgradProjOp`. -/
theorem cyclicSubgradProjOp_sub_self (μ : ℝ) (g : H → ℝ) (ℓ : H → H) (x : H) :
    cyclicSubgradProjOp μ g ℓ x - x = -((μ * (posPartFun g x / ‖ℓ x‖ ^ 2)) • ℓ x) :=
  sub_sub_cancel_left x _
end CyclicSubgradDefs
section CyclicSubgradTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : ℝ} {g : H → ℝ} {ℓ : H → H}
/-- Squared-norm displacement identity $\|T(x) - x\|^2 = \mu^2 \frac{g^+(x)^2}{\|\ell(x)\|^2}$. -/
theorem norm_cyclicSubgradProjOp_sub_self_sq (μ : ℝ) {x z : H} (hz : g z ≤ 0)
    (hℓ : ℓ x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) :
    ‖cyclicSubgradProjOp μ g ℓ x - x‖ ^ 2 = μ ^ 2 * (posPartFun g x) ^ 2 / ‖ℓ x‖ ^ 2 := by
  rw [cyclicSubgradProjOp_sub_self, norm_neg, ← smul_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, norm_posPartFun_div_smul_sq hz hℓ, mul_div_assoc]
/-- Fixed-point set $\mathrm{Fix}(T) = \{x \mid g^+(x) = 0\}$ for $\mu \ne 0$. -/
theorem fixedPoints_cyclicSubgradProjOp (hμ : μ ≠ 0) (hcons : ∃ z : H, g z ≤ 0)
    (hsub : ∀ x : H, ℓ x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) :
    Function.fixedPoints (cyclicSubgradProjOp μ g ℓ) = {x : H | posPartFun g x = 0} := by
  obtain ⟨z, hz⟩ := hcons; ext x
  rw [Function.mem_fixedPoints_iff, Set.mem_ofPred_eq, posPartFun_eq_zero_iff]
  refine ⟨fun hfix ↦ ?_, cyclicSubgradProjOp_of_nonpos μ ℓ⟩
  by_contra hnot; push Not at hnot
  have hsq : ‖cyclicSubgradProjOp μ g ℓ x - x‖ ^ 2 = 0 := by rw [hfix]; simp
  rw [norm_cyclicSubgradProjOp_sub_self_sq μ hz (hsub x)] at hsq
  exact (div_pos (mul_pos (sq_pos_of_ne_zero hμ) (sq_pos_of_pos (posPartFun_pos_iff.mpr hnot)))
    (norm_subgradient_sq_pos_of_pos hz hnot (hsub x))).ne' hsq
/-- Squared-norm contraction bound for `cyclicSubgradProjOp` when $\mu \ge 0$ and $g(z) \le 0$. -/
theorem norm_cyclicSubgradProjOp_sub_sq_le (hμ : 0 ≤ μ) (x : H) {z : H} (hz : g z ≤ 0)
    (hℓ : ℓ x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) :
    ‖cyclicSubgradProjOp μ g ℓ x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - μ * (2 - μ) * (posPartFun g x) ^ 2 / ‖ℓ x‖ ^ 2 := by
  set u : H := (posPartFun g x / ‖ℓ x‖ ^ 2) • ℓ x
  have hsub_eq : cyclicSubgradProjOp μ g ℓ x - z = (x - z) - μ • u := by
    rw [cyclicSubgradProjOp_apply, smul_smul]; abel
  have hu_norm : ‖μ • u‖ ^ 2 = μ ^ 2 * (posPartFun g x) ^ 2 / ‖ℓ x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_posPartFun_div_smul_sq hz hℓ,
      mul_div_assoc]
  have heq : -2 * ⟪x - z, μ • u⟫_ℝ = 2 * μ * ((posPartFun g x / ‖ℓ x‖ ^ 2) * ⟪ℓ x, z - x⟫_ℝ) := by
    rw [show x - z = -(z - x) by abel, inner_neg_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm]; ring
  rw [hsub_eq, norm_sub_sq_real, hu_norm]
  linarith [heq, mul_le_mul_of_nonneg_left (div_norm_sq_mul_inner_le hz hℓ)
    (mul_nonneg zero_le_two hμ), show 2 * μ * (-(posPartFun g x) ^ 2 / ‖ℓ x‖ ^ 2) +
    μ ^ 2 * (posPartFun g x) ^ 2 / ‖ℓ x‖ ^ 2 =
    -(μ * (2 - μ) * (posPartFun g x) ^ 2 / ‖ℓ x‖ ^ 2) by ring]
/-- Strong quasi-nonexpansiveness of `cyclicSubgradProjOp μ g ℓ` for $\mu \in (0, 2)$. -/
theorem isStronglyQuasiNonexpansive_cyclicSubgradProjOp (hμ : μ ∈ Set.Ioo 0 2)
    (hcons : ∃ z : H, g z ≤ 0)
    (hsub : ∀ x : H, ℓ x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) :
    IsStronglyQuasiNonexpansive ((2 - μ) / μ) (cyclicSubgradProjOp μ g ℓ) := by
  rw [isStronglyQuasiNonexpansive_iff]; intro x z hz_fix
  rw [fixedPoints_cyclicSubgradProjOp hμ.1.ne' hcons hsub, Set.mem_ofPred_eq,
    posPartFun_eq_zero_iff] at hz_fix
  have hstep := norm_cyclicSubgradProjOp_sub_sq_le hμ.1.le x hz_fix (hsub x)
  have hres : ((2 - μ) / μ) * ‖x - cyclicSubgradProjOp μ g ℓ x‖ ^ 2 =
      μ * (2 - μ) * (posPartFun g x) ^ 2 / ‖ℓ x‖ ^ 2 := by
    rw [norm_sub_rev, norm_cyclicSubgradProjOp_sub_self_sq μ hz_fix (hsub x)]; field_simp [hμ.1.ne']
  linarith
/-- For $\mu \in (0, 2)$, `cyclicSubgradProjOp μ g ℓ` is strictly quasi-nonexpansive. -/
theorem isStrictlyQuasiNonexpansive_cyclicSubgradProjOp (hμ : μ ∈ Set.Ioo 0 2)
    (hcons : ∃ z : H, g z ≤ 0)
    (hsub : ∀ x : H, ℓ x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) :
    IsStrictlyQuasiNonexpansive (cyclicSubgradProjOp μ g ℓ) :=
  IsStronglyQuasiNonexpansive.isStrictlyQuasiNonexpansive
    (isStronglyQuasiNonexpansive_cyclicSubgradProjOp hμ hcons hsub)
    (div_pos (sub_pos.mpr hμ.2) hμ.1)
/-- For $\mu \in [0, 1]$, `cyclicSubgradProjOp μ g ℓ` is a cutter operator. -/
theorem isCutter_cyclicSubgradProjOp (hμ : μ ∈ Set.Icc 0 1) (hcons : ∃ z : H, g z ≤ 0)
    (hsub : ∀ x : H, ℓ x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) :
    IsCutter (cyclicSubgradProjOp μ g ℓ) := by
  rcases eq_or_lt_of_le hμ.1 with rfl | hpos
  · have hid : cyclicSubgradProjOp 0 g ℓ = id := by ext x; simp [cyclicSubgradProjOp_apply]
    rw [hid]; exact isCutter_id
  · exact isCutter_iff_isStronglyQuasiNonexpansive_one.mpr
      ((isStronglyQuasiNonexpansive_cyclicSubgradProjOp ⟨hpos, by linarith [hμ.2]⟩ hcons hsub).mono
        ((le_div_iff₀ hpos).mpr (by linarith [hμ.2])))
/-- Demiclosedness at $0$ of `fun x ↦ cyclicSubgradProjOp μ g ℓ x - x` for bounded $\ell$. -/
theorem isDemiclosedAtZero_cyclicSubgradProjOp_sub_id (hμ : μ ≠ 0) (hcons : ∃ z : H, g z ≤ 0)
    (hsub : ∀ x : H, ℓ x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x)
    (hbdd : ∀ S : Set H, Bornology.IsBounded S → Bornology.IsBounded (ℓ '' S)) :
    IsDemiclosedAtZero (fun x ↦ cyclicSubgradProjOp μ g ℓ x - x) := by
  obtain ⟨z, hz⟩ := hcons; rw [isDemiclosedAtZero_iff]; intro x y hx_weak hres_zero
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (hbdd (Set.range x) hx_weak.isBounded_range_of_toWeakSpace)
  set M : ℝ := max 0 C; have hnorm_res := tendsto_zero_iff_norm_tendsto_zero.mp hres_zero
  have hpos_le : ∀ k : ℕ,
      posPartFun g (x k) ≤ (M / |μ|) * ‖cyclicSubgradProjOp μ g ℓ (x k) - x k‖ := fun k ↦ by
    by_cases hgk : g (x k) ≤ 0
    · rw [posPartFun_eq_zero_iff.mpr hgk]
      exact mul_nonneg (div_nonneg (le_max_left 0 C) (abs_nonneg μ)) (norm_nonneg _)
    · push Not at hgk
      have hℓ_pos : 0 < ‖ℓ (x k)‖ := norm_pos_iff.mpr (subgradient_ne_zero_of_pos hz hgk (hsub _))
      have hnorm_eq : ‖cyclicSubgradProjOp μ g ℓ (x k) - x k‖ =
          |μ| * posPartFun g (x k) / ‖ℓ (x k)‖ :=
        (sq_eq_sq₀ (norm_nonneg _)
          (div_nonneg (mul_nonneg (abs_nonneg μ) (posPartFun_nonneg g _)) hℓ_pos.le)).mp
          (by rw [norm_cyclicSubgradProjOp_sub_self_sq μ hz (hsub (x k)), div_pow, mul_pow, sq_abs])
      rw [hnorm_eq, show (M / |μ|) * (|μ| * posPartFun g (x k) / ‖ℓ (x k)‖) =
        posPartFun g (x k) * (M / ‖ℓ (x k)‖) by field_simp [(abs_pos.mpr hμ).ne', hℓ_pos.ne']]
      exact le_mul_of_one_le_right (posPartFun_nonneg g _) ((one_le_div hℓ_pos).mpr
        ((hC (ℓ (x k)) ⟨x k, Set.mem_range_self k, rfl⟩).trans (le_max_right 0 C)))
  have hpos_tendsto : Tendsto (fun k ↦ posPartFun g (x k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ posPartFun_nonneg g (x k)) hpos_le
      (by simpa only [mul_zero] using hnorm_res.const_mul (M / |μ|))
  rw [cyclicSubgradProjOp_of_nonpos μ ℓ
    (nonpos_of_tendsto_toWeakSpace_of_tendsto_posPartFun hx_weak (hsub y) hpos_tendsto), sub_self]
/-- Finite-dimensional demiclosedness at $0$ of `fun x ↦ cyclicSubgradProjOp μ g ℓ x - x`. -/
theorem isDemiclosedAtZero_cyclicSubgradProjOp_sub_id_of_finiteDimensional
    [FiniteDimensional ℝ H] (hμ : μ ≠ 0) (hg : ConvexOn ℝ Set.univ g) (hcons : ∃ z : H, g z ≤ 0)
    (hsub : ∀ x : H, ℓ x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g w : EReal)) x) :
    IsDemiclosedAtZero (fun x ↦ cyclicSubgradProjOp μ g ℓ x - x) :=
  isDemiclosedAtZero_cyclicSubgradProjOp_sub_id hμ hcons hsub fun _ hS ↦
    isBounded_image_of_mem_subdifferential_innerₗ hg hsub hS
end CyclicSubgradTheory
/-! ### Parallel Block Subgradient Projection Operator and Optimal Step Size -/
section ParallelSubgradDefs
variable {H J : Type*} [NormedAddCommGroup H] [Module ℝ H]
/-- Weighted block subgradient direction $d_B(x)$. -/
noncomputable def parallelSubgradDir (B : Finset J) (ω : J → ℝ) (g : J → H → ℝ) (ℓ : J → H → H)
    (x : H) : H :=
  ∑ i ∈ B, (ω i * (posPartFun (g i) x / ‖ℓ i x‖ ^ 2)) • ℓ i x
/-- Definitional equality for `parallelSubgradDir`. -/
theorem parallelSubgradDir_def (B : Finset J) (ω : J → ℝ) (g : J → H → ℝ) (ℓ : J → H → H) :
    parallelSubgradDir B ω g ℓ =
      fun x ↦ ∑ i ∈ B, (ω i * (posPartFun (g i) x / ‖ℓ i x‖ ^ 2)) • ℓ i x := rfl
/-- Pointwise evaluation formula for `parallelSubgradDir`. -/
@[simp, grind =] theorem parallelSubgradDir_apply (B : Finset J) (ω : J → ℝ) (g : J → H → ℝ)
    (ℓ : J → H → H) (x : H) : parallelSubgradDir B ω g ℓ x =
      ∑ i ∈ B, (ω i * (posPartFun (g i) x / ‖ℓ i x‖ ^ 2)) • ℓ i x := rfl
/-- Adaptive step size $\mu_B(x)$ for parallel block subgradient projection. -/
noncomputable def parallelSubgradStep (B : Finset J) (ω : J → ℝ) (g : J → H → ℝ) (ℓ : J → H → H)
    (x : H) : ℝ :=
  (∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2) / ‖parallelSubgradDir B ω g ℓ x‖ ^ 2
/-- Definitional equality for `parallelSubgradStep`. -/
theorem parallelSubgradStep_def (B : Finset J) (ω : J → ℝ) (g : J → H → ℝ) (ℓ : J → H → H) :
    parallelSubgradStep B ω g ℓ = fun x ↦
      (∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2) /
        ‖parallelSubgradDir B ω g ℓ x‖ ^ 2 := rfl
/-- Pointwise evaluation formula for `parallelSubgradStep`. -/
@[simp, grind =] theorem parallelSubgradStep_apply (B : Finset J) (ω : J → ℝ) (g : J → H → ℝ)
    (ℓ : J → H → H) (x : H) : parallelSubgradStep B ω g ℓ x =
      (∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2) /
        ‖parallelSubgradDir B ω g ℓ x‖ ^ 2 := rfl
/-- Parallel block subgradient operator $T_{B, \mu}(x) = x - \mu d_B(x)$. -/
noncomputable def parallelSubgradOp (B : Finset J) (μ : ℝ) (ω : J → ℝ) (g : J → H → ℝ)
    (ℓ : J → H → H) (x : H) : H := x - μ • parallelSubgradDir B ω g ℓ x
/-- Definitional equality for `parallelSubgradOp`. -/
theorem parallelSubgradOp_def (B : Finset J) (μ : ℝ) (ω : J → ℝ) (g : J → H → ℝ) (ℓ : J → H → H) :
    parallelSubgradOp B μ ω g ℓ = fun x ↦ x - μ • parallelSubgradDir B ω g ℓ x := rfl
/-- Pointwise evaluation formula for `parallelSubgradOp`. -/
@[simp, grind =] theorem parallelSubgradOp_apply (B : Finset J) (μ : ℝ) (ω : J → ℝ) (g : J → H → ℝ)
    (ℓ : J → H → H) (x : H) : parallelSubgradOp B μ ω g ℓ x =
      x - μ • parallelSubgradDir B ω g ℓ x :=
  rfl
/-- Parallel block subgradient projection operator $T_B(x) = x - \mu_B(x) d_B(x)$. -/
noncomputable def parallelSubgradProjOp (B : Finset J) (ω : J → ℝ) (g : J → H → ℝ) (ℓ : J → H → H)
    (x : H) : H := parallelSubgradOp B (parallelSubgradStep B ω g ℓ x) ω g ℓ x
/-- Definitional equality for `parallelSubgradProjOp`. -/
theorem parallelSubgradProjOp_def (B : Finset J) (ω : J → ℝ) (g : J → H → ℝ) (ℓ : J → H → H) :
    parallelSubgradProjOp B ω g ℓ =
      fun x ↦ parallelSubgradOp B (parallelSubgradStep B ω g ℓ x) ω g ℓ x := rfl
/-- Pointwise evaluation formula for `parallelSubgradProjOp`. -/
@[simp, grind =] theorem parallelSubgradProjOp_apply (B : Finset J) (ω : J → ℝ) (g : J → H → ℝ)
    (ℓ : J → H → H) (x : H) : parallelSubgradProjOp B ω g ℓ x =
      x - parallelSubgradStep B ω g ℓ x • parallelSubgradDir B ω g ℓ x := rfl
/-- When $g_i(x) \le 0$ for all $i \in B$, `parallelSubgradProjOp B ω g ℓ x = x`. -/
theorem parallelSubgradProjOp_of_forall_le_zero {B : Finset J} (ω : J → ℝ) {g : J → H → ℝ}
    (ℓ : J → H → H) {x : H} (hx : ∀ i ∈ B, g i x ≤ 0) :
    parallelSubgradProjOp B ω g ℓ x = x := by
  have hdir : parallelSubgradDir B ω g ℓ x = 0 := Finset.sum_eq_zero fun i hi ↦ by
    rw [posPartFun_eq_zero_iff.mpr (hx i hi), zero_div, mul_zero, zero_smul]
  rw [parallelSubgradProjOp_apply, hdir, smul_zero, sub_zero]
end ParallelSubgradDefs
section ParallelSubgradSingleton
/-- Singleton reduction of `parallelSubgradProjOp` to `cyclicSubgradProjOp 1`. -/
theorem parallelSubgradProjOp_singleton {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (i : J) (g : J → H → ℝ) (ℓ : J → H → H) :
    parallelSubgradProjOp ({i} : Finset J) (fun _ ↦ 1) g ℓ = cyclicSubgradProjOp 1 (g i) (ℓ i) := by
  ext x; rw [parallelSubgradProjOp_apply, cyclicSubgradProjOp_apply]
  have hdir : parallelSubgradDir ({i} : Finset J) (fun _ ↦ 1) g ℓ x =
      (posPartFun (g i) x / ‖ℓ i x‖ ^ 2) • ℓ i x := by
    rw [parallelSubgradDir_apply, Finset.sum_singleton, one_mul]
  rw [parallelSubgradStep_apply, Finset.sum_singleton, one_mul, one_mul, hdir]
  rcases eq_or_ne (posPartFun (g i) x) 0 with hp0 | hp_ne
  · rw [hp0, zero_div, zero_smul, smul_zero]
  · rcases eq_or_ne (ℓ i x) 0 with hℓ0 | hℓ_ne
    · rw [hℓ0, smul_zero, smul_zero]
    · have hnorm_ne : ‖ℓ i x‖ ≠ 0 := norm_ne_zero_iff.mpr hℓ_ne
      have hstep : posPartFun (g i) x ^ 2 / ‖ℓ i x‖ ^ 2 /
          ‖(posPartFun (g i) x / ‖ℓ i x‖ ^ 2) • ℓ i x‖ ^ 2 = 1 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hp_ne, hnorm_ne]
      rw [hstep, one_smul]
end ParallelSubgradSingleton
section ParallelSubgradTheory
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Finset J} {ω : J → ℝ} {g : J → H → ℝ} {ℓ : J → H → H}
private lemma inner_parallelSubgradDir_le (hω_nonneg : ∀ i ∈ B, 0 ≤ ω i) {x z : H}
    (hz : ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) :
    ⟪z - x, parallelSubgradDir B ω g ℓ x⟫_ℝ ≤
      -(∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2) := by
  rw [parallelSubgradDir_apply, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [real_inner_smul_right, real_inner_comm (ℓ i x) (z - x), mul_assoc]
  linarith [mul_le_mul_of_nonneg_left (div_norm_sq_mul_inner_le (hz i hi) (hsub i hi))
    (hω_nonneg i hi), show ω i * (-(posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2) =
    -(ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2) by ring]
/-- General-step squared-norm inequality for `parallelSubgradOp`. -/
theorem norm_parallelSubgradOp_sub_sq_le {μ : ℝ} (hμ : 0 ≤ μ) (hω_nonneg : ∀ i ∈ B, 0 ≤ ω i)
    (x : H) {z : H} (hz : ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) :
    ‖parallelSubgradOp B μ ω g ℓ x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - 2 * μ * (∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2) +
        μ ^ 2 * ‖parallelSubgradDir B ω g ℓ x‖ ^ 2 := by
  have hinner_d := inner_parallelSubgradDir_le hω_nonneg hz hsub
  rw [parallelSubgradOp_apply, show x - μ • parallelSubgradDir B ω g ℓ x - z =
    (x - z) - μ • parallelSubgradDir B ω g ℓ x by abel, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, show x - z = -(z - x) by abel, inner_neg_left,
    real_inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left hinner_d (mul_nonneg zero_le_two hμ)]
private lemma norm_parallelSubgradDir_sq_le_sum (hω_nonneg : ∀ i ∈ B, 0 ≤ ω i)
    (hω_sum : ∑ i ∈ B, ω i = 1) {x z : H} (hz : ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) :
    ‖parallelSubgradDir B ω g ℓ x‖ ^ 2 ≤
      ∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2 := by
  set d := parallelSubgradDir B ω g ℓ x
  let v : J → H := fun i ↦ (posPartFun (g i) x / ‖ℓ i x‖ ^ 2) • ℓ i x
  have hd_eq : ∑ i ∈ B, ω i • v i = d := by simp only [d, v, parallelSubgradDir_apply, smul_smul]
  have hvar : 0 ≤ ∑ i ∈ B, ω i * ‖v i - d‖ ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hω_nonneg i hi) (sq_nonneg _)
  have hterm : ∀ i ∈ B, ω i * ‖v i - d‖ ^ 2 =
      ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2 - 2 * ⟪ω i • v i, d⟫_ℝ + ω i * ‖d‖ ^ 2 :=
    fun i hi ↦ by
      have hsmul_in : ⟪ω i • v i, d⟫_ℝ = ω i * ⟪v i, d⟫_ℝ := real_inner_smul_left (v i) d (ω i)
      rw [norm_sub_sq_real (v i) d, norm_posPartFun_div_smul_sq (hz i hi) (hsub i hi), hsmul_in,
        mul_div_assoc]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← sum_inner, hd_eq, real_inner_self_eq_norm_sq, ← Finset.sum_mul, hω_sum, one_mul] at hvar
  linarith
/-- Whenever some constraint in $B$ is violated at $x$, `parallelSubgradDir B ω g ℓ x ≠ 0`. -/
theorem parallelSubgradDir_ne_zero_of_exists_pos (hω_pos : ∀ i ∈ B, 0 < ω i) {x : H}
    (hx : ∃ i ∈ B, 0 < g i x) (hcons : ∃ z : H, ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) :
    parallelSubgradDir B ω g ℓ x ≠ 0 := by
  obtain ⟨i₀, hi₀B, hgi₀⟩ := hx; obtain ⟨z, hz⟩ := hcons; intro hd0
  have hinner_d := inner_parallelSubgradDir_le (fun i hi ↦ (hω_pos i hi).le) hz hsub
  rw [hd0, inner_zero_right] at hinner_d
  have hterm_pos : 0 < ω i₀ * (posPartFun (g i₀) x) ^ 2 / ‖ℓ i₀ x‖ ^ 2 :=
    div_pos (mul_pos (hω_pos i₀ hi₀B) (sq_pos_of_pos (posPartFun_pos_iff.mpr hgi₀)))
      (norm_subgradient_sq_pos_of_pos (hz i₀ hi₀B) hgi₀ (hsub i₀ hi₀B))
  linarith [hterm_pos.trans_le (Finset.single_le_sum
    (f := fun i ↦ ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2)
    (fun i hi ↦ div_nonneg (mul_nonneg (hω_pos i hi).le (sq_nonneg _)) (sq_nonneg _)) hi₀B)]
/-- Whenever some constraint in $B$ is violated at $x$, $1 \le \mu_B(x)$. -/
theorem one_le_parallelSubgradStep_of_exists_pos (hω_pos : ∀ i ∈ B, 0 < ω i)
    (hω_sum : ∑ i ∈ B, ω i = 1) {x : H} (hx : ∃ i ∈ B, 0 < g i x)
    (hcons : ∃ z : H, ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) :
    1 ≤ parallelSubgradStep B ω g ℓ x := by
  obtain ⟨z, hz⟩ := hcons
  rw [parallelSubgradStep_apply, one_le_div (sq_pos_of_pos (norm_pos_iff.mpr
    (parallelSubgradDir_ne_zero_of_exists_pos hω_pos hx ⟨z, hz⟩ hsub)))]
  exact norm_parallelSubgradDir_sq_le_sum (fun i hi ↦ (hω_pos i hi).le) hω_sum hz hsub
/-- Strict uniqueness of the quadratic minimizer `parallelSubgradStep`. -/
theorem parallelSubgradStep_quad_strict_min {x : H} (hd : parallelSubgradDir B ω g ℓ x ≠ 0)
    {μ : ℝ} (hμ : μ ≠ parallelSubgradStep B ω g ℓ x) :
    -2 * parallelSubgradStep B ω g ℓ x *
        (∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2) +
      (parallelSubgradStep B ω g ℓ x) ^ 2 * ‖parallelSubgradDir B ω g ℓ x‖ ^ 2 <
    -2 * μ * (∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2) +
      μ ^ 2 * ‖parallelSubgradDir B ω g ℓ x‖ ^ 2 := by
  set A := ∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2
  set D := ‖parallelSubgradDir B ω g ℓ x‖ ^ 2
  have hD_pos : 0 < D := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hpos : 0 < D * (μ - parallelSubgradStep B ω g ℓ x) ^ 2 :=
    mul_pos hD_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hμ))
  rw [parallelSubgradStep_apply] at hpos ⊢; refine sub_pos.mp ?_
  convert hpos using 1; field_simp [hD_pos.ne']; ring
/-- Quadratic minimization property of `parallelSubgradStep` over all $\mu \in \mathbb{R}$. -/
theorem parallelSubgradStep_quad_min {x : H} (hd : parallelSubgradDir B ω g ℓ x ≠ 0) (μ : ℝ) :
    -2 * parallelSubgradStep B ω g ℓ x *
        (∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2) +
      (parallelSubgradStep B ω g ℓ x) ^ 2 * ‖parallelSubgradDir B ω g ℓ x‖ ^ 2 ≤
    -2 * μ * (∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2) +
      μ ^ 2 * ‖parallelSubgradDir B ω g ℓ x‖ ^ 2 := by
  rcases eq_or_ne μ (parallelSubgradStep B ω g ℓ x) with rfl | hne
  exacts [le_rfl, (parallelSubgradStep_quad_strict_min hd hne).le]
/-- Fixed-point set $\mathrm{Fix}(T_B) = \{x \mid \forall i \in B,\, g_i^+(x) = 0\}$. -/
theorem fixedPoints_parallelSubgradProjOp (hω_pos : ∀ i ∈ B, 0 < ω i) (hω_sum : ∑ i ∈ B, ω i = 1)
    (hcons : ∃ z : H, ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ∀ x : H,
      ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) :
    Function.fixedPoints (parallelSubgradProjOp B ω g ℓ) =
      {x : H | ∀ i ∈ B, posPartFun (g i) x = 0} := by
  ext x; simp only [Function.mem_fixedPoints_iff, Set.mem_ofPred_eq, posPartFun_eq_zero_iff]
  refine ⟨fun hfix ↦ ?_, parallelSubgradProjOp_of_forall_le_zero ω ℓ⟩
  by_contra hnot; push Not at hnot
  have hd_ne := parallelSubgradDir_ne_zero_of_exists_pos hω_pos hnot hcons fun i hi ↦ hsub i hi x
  have hstep_pos : 0 < parallelSubgradStep B ω g ℓ x := zero_lt_one.trans_le
    (one_le_parallelSubgradStep_of_exists_pos hω_pos hω_sum hnot hcons fun i hi ↦ hsub i hi x)
  have hsub_zero : parallelSubgradStep B ω g ℓ x • parallelSubgradDir B ω g ℓ x = 0 := by
    have h := congrArg (fun y ↦ x - y) hfix
    rwa [parallelSubgradProjOp_apply, sub_sub_cancel, sub_self] at h
  exact (smul_eq_zero.mp hsub_zero).elim hstep_pos.ne' hd_ne
private lemma norm_parallelSubgradProjOp_sub_self_sq_of_ne_zero {x : H}
    (hd : parallelSubgradDir B ω g ℓ x ≠ 0) :
    ‖parallelSubgradProjOp B ω g ℓ x - x‖ ^ 2 =
      (∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2) ^ 2 /
        ‖parallelSubgradDir B ω g ℓ x‖ ^ 2 := by
  set A := ∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2
  set D := ‖parallelSubgradDir B ω g ℓ x‖ ^ 2
  have hD_pos : 0 < D := sq_pos_of_pos (norm_pos_iff.mpr hd)
  rw [parallelSubgradProjOp_apply, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  change (A / D) ^ 2 * D = A ^ 2 / D; field_simp [hD_pos.ne']
private lemma sq_sum_posPartFun_le_mul_norm_sub_sq (hω_pos : ∀ i ∈ B, 0 < ω i)
    (hω_sum : ∑ i ∈ B, ω i = 1) (hcons : ∃ z : H, ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ∀ x : H,
      ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) (x : H) :
    (∑ i ∈ B, ω i * posPartFun (g i) x) ^ 2 ≤
      (∑ i ∈ B, ω i * ‖ℓ i x‖ ^ 2) * ‖parallelSubgradProjOp B ω g ℓ x - x‖ ^ 2 := by
  classical
  by_cases hall : ∀ i ∈ B, g i x ≤ 0
  · have h0 : ∑ i ∈ B, ω i * posPartFun (g i) x = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [posPartFun_eq_zero_iff.mpr (hall i hi), mul_zero]
    rw [h0, zero_pow two_ne_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hω_pos i hi).le (sq_nonneg _))
      (sq_nonneg _)
  · push Not at hall; obtain ⟨z, hz⟩ := hcons
    set A := ∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2
    set D := ‖parallelSubgradDir B ω g ℓ x‖ ^ 2
    have hd_ne := parallelSubgradDir_ne_zero_of_exists_pos hω_pos hall ⟨z, hz⟩
      fun i hi ↦ hsub i hi x
    have h1_step : 1 ≤ A / D := one_le_parallelSubgradStep_of_exists_pos hω_pos hω_sum hall
      ⟨z, hz⟩ fun i hi ↦ hsub i hi x
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun i hi ↦
      div_nonneg (mul_nonneg (hω_pos i hi).le (sq_nonneg _)) (sq_nonneg _)
    have hA_le_res : A ≤ ‖parallelSubgradProjOp B ω g ℓ x - x‖ ^ 2 := by
      rw [norm_parallelSubgradProjOp_sub_self_sq_of_ne_zero hd_ne]; change A ≤ A ^ 2 / D
      linarith [mul_le_mul_of_nonneg_left h1_step hA_nonneg, show A * (A / D) = A ^ 2 / D by ring]
    let u : J → ℝ := fun i ↦ Real.sqrt (ω i) * (posPartFun (g i) x / ‖ℓ i x‖)
    let v : J → ℝ := fun i ↦ Real.sqrt (ω i) * ‖ℓ i x‖
    have huv : ∀ i ∈ B, ω i * posPartFun (g i) x = u i * v i := fun i hi ↦ by
      dsimp only [u, v]
      by_cases hgi : g i x ≤ 0
      · rw [posPartFun_eq_zero_iff.mpr hgi]; simp
      · push Not at hgi
        have hne : ‖ℓ i x‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (subgradient_ne_zero_of_pos (hz i hi) hgi (hsub i hi x))
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (hω_pos i hi).le, div_mul_cancel₀ _ hne]
    have hu_sq : ∑ i ∈ B, u i ^ 2 = A := Finset.sum_congr rfl fun i hi ↦ by
      dsimp only [u]; rw [mul_pow, Real.sq_sqrt (hω_pos i hi).le, div_pow, mul_div_assoc]
    have hv_sq : ∑ i ∈ B, v i ^ 2 = ∑ i ∈ B, ω i * ‖ℓ i x‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by dsimp only [v]; rw [mul_pow, Real.sq_sqrt (hω_pos i hi).le]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq B u v
    rw [← Finset.sum_congr rfl huv, hu_sq, hv_sq] at hcs
    exact hcs.trans (by
      rw [mul_comm A]
      exact mul_le_mul_of_nonneg_left hA_le_res
        (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hω_pos i hi).le (sq_nonneg _)))
/-- Outside $\mathrm{Fix}(T_B)$, $N(x) = \sum_{i \in B} \omega_i \|\ell_i(x)\|^2 > 0$. -/
theorem sum_mul_norm_subgradient_sq_pos (hω_pos : ∀ i ∈ B, 0 < ω i) (hω_sum : ∑ i ∈ B, ω i = 1)
    (hcons : ∃ z : H, ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ∀ x : H,
      ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x)
    {x : H} (hx : x ∉ Function.fixedPoints (parallelSubgradProjOp B ω g ℓ)) :
    0 < ∑ i ∈ B, ω i * ‖ℓ i x‖ ^ 2 := by
  rw [fixedPoints_parallelSubgradProjOp hω_pos hω_sum hcons hsub, Set.mem_ofPred_eq] at hx
  simp only [posPartFun_eq_zero_iff] at hx; push Not at hx
  obtain ⟨i₀, hi₀B, hgi₀⟩ := hx; obtain ⟨z, hz⟩ := hcons
  exact (mul_pos (hω_pos i₀ hi₀B)
    (norm_subgradient_sq_pos_of_pos (hz i₀ hi₀B) hgi₀ (hsub i₀ hi₀B x))).trans_le
    (Finset.single_le_sum (f := fun i ↦ ω i * ‖ℓ i x‖ ^ 2)
      (fun i hi ↦ mul_nonneg (hω_pos i hi).le (sq_nonneg _)) hi₀B)
/-- `parallelSubgradProjOp B ω g ℓ` is a cutter ($1$-strongly quasi-nonexpansive) operator. -/
theorem isCutter_parallelSubgradProjOp (hω_pos : ∀ i ∈ B, 0 < ω i) (hω_sum : ∑ i ∈ B, ω i = 1)
    (hcons : ∃ z : H, ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ∀ x : H,
      ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) :
    IsCutter (parallelSubgradProjOp B ω g ℓ) := by
  refine isCutter_iff_isStronglyQuasiNonexpansive_one.mpr
    (isStronglyQuasiNonexpansive_iff.mpr fun x z hz_fix ↦ ?_)
  rw [fixedPoints_parallelSubgradProjOp hω_pos hω_sum hcons hsub, Set.mem_ofPred_eq] at hz_fix
  have hz : ∀ i ∈ B, g i z ≤ 0 := fun i hi ↦ posPartFun_eq_zero_iff.mp (hz_fix i hi)
  by_cases hx : ∀ i ∈ B, g i x ≤ 0
  · rw [parallelSubgradProjOp_of_forall_le_zero ω ℓ hx, sub_self, norm_zero]
    linarith [sq_nonneg (0 : ℝ)]
  · push Not at hx
    set A := ∑ i ∈ B, ω i * (posPartFun (g i) x) ^ 2 / ‖ℓ i x‖ ^ 2
    set D := ‖parallelSubgradDir B ω g ℓ x‖ ^ 2
    have hd_ne := parallelSubgradDir_ne_zero_of_exists_pos hω_pos hx hcons fun i hi ↦ hsub i hi x
    have hD_pos : 0 < D := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
    have hstep := norm_parallelSubgradOp_sub_sq_le
      (zero_le_one.trans (one_le_parallelSubgradStep_of_exists_pos hω_pos hω_sum hx hcons
        fun i hi ↦ hsub i hi x)) (fun i hi ↦ (hω_pos i hi).le) x hz fun i hi ↦ hsub i hi x
    have hres : ‖x - parallelSubgradProjOp B ω g ℓ x‖ ^ 2 = A ^ 2 / D := by
      rw [norm_sub_rev, norm_parallelSubgradProjOp_sub_self_sq_of_ne_zero hd_ne]
    have halg : -2 * (A / D) * A + (A / D) ^ 2 * D = -(A ^ 2 / D) := by
      field_simp [hD_pos.ne']; ring
    rw [one_mul, hres]; rw [parallelSubgradStep_apply] at hstep
    change ‖parallelSubgradOp B (A / D) ω g ℓ x - z‖ ^ 2 + A ^ 2 / D ≤ ‖x - z‖ ^ 2
    change ‖parallelSubgradOp B (A / D) ω g ℓ x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - 2 * (A / D) * A + (A / D) ^ 2 * D at hstep
    linarith
/-- Quantitative Cauchy–Schwarz squared-norm descent bound for `parallelSubgradProjOp`. -/
theorem norm_parallelSubgradProjOp_sub_sq_le (hω_pos : ∀ i ∈ B, 0 < ω i)
    (hω_sum : ∑ i ∈ B, ω i = 1) (hcons : ∃ z : H, ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ∀ x : H,
      ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x)
    {x z : H} (hx : x ∉ Function.fixedPoints (parallelSubgradProjOp B ω g ℓ))
    (hz : z ∈ Function.fixedPoints (parallelSubgradProjOp B ω g ℓ)) :
    ‖parallelSubgradProjOp B ω g ℓ x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - (∑ i ∈ B, ω i * posPartFun (g i) x) ^ 2 / (∑ i ∈ B, ω i * ‖ℓ i x‖ ^ 2) := by
  have hcut := isStronglyQuasiNonexpansive_iff.mp
    (isCutter_iff_isStronglyQuasiNonexpansive_one.mp
      (isCutter_parallelSubgradProjOp hω_pos hω_sum hcons hsub)) x z hz
  rw [one_mul, norm_sub_rev x (parallelSubgradProjOp B ω g ℓ x)] at hcut
  have hdiv : (∑ i ∈ B, ω i * posPartFun (g i) x) ^ 2 / (∑ i ∈ B, ω i * ‖ℓ i x‖ ^ 2) ≤
      ‖parallelSubgradProjOp B ω g ℓ x - x‖ ^ 2 := by
    rw [div_le_iff₀ (sum_mul_norm_subgradient_sq_pos hω_pos hω_sum hcons hsub hx), mul_comm]
    exact sq_sum_posPartFun_le_mul_norm_sub_sq hω_pos hω_sum hcons hsub x
  linarith
/-- Uniform-constant version of Eq. (`\ref{t2ap}`) on any bounded set $S \subseteq H$: there
exists $N > 0$ (independent of $x \in S$) such that for all $x \in S$ and
$z \in \mathrm{Fix}(T_B)$,
$\|T_B(x) - z\|^2 \le \|x - z\|^2 - \frac{(\sum_{i \in B} \omega_i g_i^+(x))^2}{N}$. -/
theorem exists_pos_norm_parallelSubgradProjOp_sub_sq_le_of_bounded
    (hω_pos : ∀ i ∈ B, 0 < ω i) (hω_sum : ∑ i ∈ B, ω i = 1)
    (hcons : ∃ z : H, ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ∀ x : H,
      ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x)
    (hbdd : ∀ i ∈ B, ∀ S : Set H, Bornology.IsBounded S → Bornology.IsBounded (ℓ i '' S))
    {S : Set H} (hS : Bornology.IsBounded S) :
    ∃ N > 0, ∀ x ∈ S, ∀ z ∈ Function.fixedPoints (parallelSubgradProjOp B ω g ℓ),
      ‖parallelSubgradProjOp B ω g ℓ x - z‖ ^ 2 ≤
        ‖x - z‖ ^ 2 - (∑ i ∈ B, ω i * posPartFun (g i) x) ^ 2 / N := by
  classical
  have hC_ex : ∀ i : J, ∃ C : ℝ, i ∈ B → ∀ x ∈ S, ‖ℓ i x‖ ≤ C := fun i ↦ by
    by_cases hi : i ∈ B
    · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hbdd i hi S hS)
      exact ⟨C, fun _ x hxS ↦ hC (ℓ i x) ⟨x, hxS, rfl⟩⟩
    · exact ⟨0, fun h ↦ False.elim (hi h)⟩
  choose C hC_le using hC_ex
  set N : ℝ := max 1 (∑ i ∈ B, ω i * C i ^ 2)
  refine ⟨N, zero_lt_one.trans_le (le_max_left 1 _), fun x hxS z hz ↦ ?_⟩
  by_cases hx_fix : x ∈ Function.fixedPoints (parallelSubgradProjOp B ω g ℓ)
  · have hfix_eq : parallelSubgradProjOp B ω g ℓ x = x :=
      Function.mem_fixedPoints_iff.mp hx_fix
    rw [fixedPoints_parallelSubgradProjOp hω_pos hω_sum hcons hsub, Set.mem_ofPred_eq] at hx_fix
    have hsum_zero : ∑ i ∈ B, ω i * posPartFun (g i) x = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [hx_fix i hi, mul_zero]
    rw [hfix_eq, hsum_zero, zero_pow two_ne_zero, zero_div, sub_zero]
  · have hNx_pos : 0 < ∑ i ∈ B, ω i * ‖ℓ i x‖ ^ 2 :=
      sum_mul_norm_subgradient_sq_pos hω_pos hω_sum hcons hsub hx_fix
    have hNx_le_N : ∑ i ∈ B, ω i * ‖ℓ i x‖ ^ 2 ≤ N :=
      (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hC_le i hi x hxS) 2) (hω_pos i hi).le).trans
        (le_max_right 1 _)
    have hdiv : (∑ i ∈ B, ω i * posPartFun (g i) x) ^ 2 / N ≤
        (∑ i ∈ B, ω i * posPartFun (g i) x) ^ 2 / (∑ i ∈ B, ω i * ‖ℓ i x‖ ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hNx_pos hNx_le_N
    linarith [norm_parallelSubgradProjOp_sub_sq_le hω_pos hω_sum hcons hsub hx_fix hz]
/-- `parallelSubgradProjOp B ω g ℓ` is strictly quasi-nonexpansive. -/
theorem isStrictlyQuasiNonexpansive_parallelSubgradProjOp (hω_pos : ∀ i ∈ B, 0 < ω i)
    (hω_sum : ∑ i ∈ B, ω i = 1) (hcons : ∃ z : H, ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ∀ x : H,
      ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) :
    IsStrictlyQuasiNonexpansive (parallelSubgradProjOp B ω g ℓ) :=
  IsStronglyQuasiNonexpansive.isStrictlyQuasiNonexpansive
    (isCutter_iff_isStronglyQuasiNonexpansive_one.mp
      (isCutter_parallelSubgradProjOp hω_pos hω_sum hcons hsub)) zero_lt_one
/-- Demiclosedness at $0$ of `fun x ↦ parallelSubgradProjOp B ω g ℓ x - x` for bounded $\ell_i$. -/
theorem isDemiclosedAtZero_parallelSubgradProjOp_sub_id (hω_pos : ∀ i ∈ B, 0 < ω i)
    (hω_sum : ∑ i ∈ B, ω i = 1) (hcons : ∃ z : H, ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ∀ x : H,
      ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x)
    (hbdd : ∀ i ∈ B, ∀ S : Set H, Bornology.IsBounded S → Bornology.IsBounded (ℓ i '' S)) :
    IsDemiclosedAtZero (fun x ↦ parallelSubgradProjOp B ω g ℓ x - x) := by
  classical
  rw [isDemiclosedAtZero_iff]; intro x y hx_weak hres_zero
  have hC_ex : ∀ i : J, ∃ C ≥ 0, i ∈ B → ∀ k : ℕ, ‖ℓ i (x k)‖ ≤ C := fun i ↦ by
    by_cases hi : i ∈ B
    · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
        (hbdd i hi (Set.range x) hx_weak.isBounded_range_of_toWeakSpace)
      exact ⟨max 0 C, le_max_left 0 C, fun _ k ↦
        (hC (ℓ i (x k)) ⟨x k, Set.mem_range_self k, rfl⟩).trans (le_max_right 0 C)⟩
    · exact ⟨0, le_rfl, fun h ↦ False.elim (hi h)⟩
  choose C hC_nonneg hC_le using hC_ex
  set M := ∑ i ∈ B, ω i * C i ^ 2
  have hN_le : ∀ k : ℕ, ∑ i ∈ B, ω i * ‖ℓ i (x k)‖ ^ 2 ≤ M := fun k ↦ Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC_le i hi k) 2) (hω_pos i hi).le
  have hsq_tendsto : Tendsto (fun k ↦ (∑ i ∈ B, ω i * posPartFun (g i) (x k)) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ (sq_sum_posPartFun_le_mul_norm_sub_sq hω_pos hω_sum hcons hsub (x k)).trans
        (mul_le_mul_of_nonneg_right (hN_le k) (sq_nonneg _)))
      (by simpa only [mul_zero, zero_pow two_ne_zero] using
        ((tendsto_zero_iff_norm_tendsto_zero.mp hres_zero).pow 2).const_mul M)
  have hsum_tendsto : Tendsto (fun k ↦ ∑ i ∈ B, ω i * posPartFun (g i) (x k)) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto; rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hω_pos i hi).le (posPartFun_nonneg (g i) (x k)))
  have hy_all : ∀ i ∈ B, g i y ≤ 0 := fun i hi ↦ by
    have hωi_tendsto : Tendsto (fun k ↦ ω i * posPartFun (g i) (x k)) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ mul_nonneg (hω_pos i hi).le (posPartFun_nonneg (g i) (x k)))
        (fun k ↦ Finset.single_le_sum (f := fun j ↦ ω j * posPartFun (g j) (x k))
          (fun j hj ↦ mul_nonneg (hω_pos j hj).le (posPartFun_nonneg (g j) (x k))) hi) hsum_tendsto
    have hmul := hωi_tendsto.const_mul (ω i)⁻¹; rw [mul_zero] at hmul
    exact nonpos_of_tendsto_toWeakSpace_of_tendsto_posPartFun hx_weak (hsub i hi y)
      (hmul.congr fun k ↦ inv_mul_cancel_left₀ (hω_pos i hi).ne' _)
  rw [parallelSubgradProjOp_of_forall_le_zero ω ℓ hy_all, sub_self]
/-- Finite-dimensional demiclosedness at $0$ of `fun x ↦ parallelSubgradProjOp B ω g ℓ x - x`. -/
theorem isDemiclosedAtZero_parallelSubgradProjOp_sub_id_of_finiteDimensional
    [FiniteDimensional ℝ H] (hω_pos : ∀ i ∈ B, 0 < ω i) (hω_sum : ∑ i ∈ B, ω i = 1)
    (hg : ∀ i ∈ B, ConvexOn ℝ Set.univ (g i)) (hcons : ∃ z : H, ∀ i ∈ B, g i z ≤ 0)
    (hsub : ∀ i ∈ B, ∀ x : H,
      ℓ i x ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (g i w : EReal)) x) :
    IsDemiclosedAtZero (fun x ↦ parallelSubgradProjOp B ω g ℓ x - x) :=
  isDemiclosedAtZero_parallelSubgradProjOp_sub_id hω_pos hω_sum hcons hsub
    fun i hi _ hS ↦ isBounded_image_of_mem_subdifferential_innerₗ (hg i hi) (hsub i hi) hS
end ParallelSubgradTheory
end Papers.arxiv_2104_14832
