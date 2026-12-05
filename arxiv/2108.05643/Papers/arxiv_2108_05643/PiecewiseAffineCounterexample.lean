module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dereich, S. Kassing, "On minimal
   representations of shallow ReLU networks", arXiv:2108.05643 (v1),
   https://arxiv.org/abs/2108.05643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05643.StandardRep
public import PaperLib.Geometry.HyperplaneArrangement.AffineArrangement
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Piecewise Affine Functions and Non-Representable Counterexample

Formalizes the first half of Section 4 (Definition 4.1, Example 4.2, and its `d₀ > 1` corollary)
of Dereich and Kassing (`arXiv:2108.05643v1`) under standard Lean axioms: piecewise affine
functions on hyperplane arrangements, the canonical correspondence between bundled
`AffineHyperplane`s and oriented `Breakline`s, open sign-cell characterization, and the
two-dimensional non-representable counterexample extended to every `d₀ > 1`.

## Main declarations

- `Papers.arxiv_2108_05643.unionBreaklines`, `Papers.arxiv_2108_05643.IsBreaklineCell`,
  `Papers.arxiv_2108_05643.IsPiecewiseAffineWithBreaklines`: Definition 4.1.
- `Papers.arxiv_2108_05643.affineHyperplaneOfBreakline`,
  `Papers.arxiv_2108_05643.exists_unique_breakline_of_affineHyperplane`: canonical bridge
  between `HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)` and oriented `Breakline d₀`.
- `Papers.arxiv_2108_05643.signCell`, `Papers.arxiv_2108_05643.isOpen_signCell`,
  `Papers.arxiv_2108_05643.convex_signCell`,
  `Papers.arxiv_2108_05643.isBreaklineCell_of_signCell_nonempty`,
  `Papers.arxiv_2108_05643.exists_signCell_of_isBreaklineCell`,
  `Papers.arxiv_2108_05643.nonneg_of_mem_closure_signCell`,
  `Papers.arxiv_2108_05643.hasGradientAt_of_eqOn_open`: open sign-cell and gradient API.
- `Papers.arxiv_2108_05643.counterexampleFunc`,
  `Papers.arxiv_2108_05643.counterexampleBreaklines`,
  `Papers.arxiv_2108_05643.isPiecewiseAffineWithBreaklines_counterexample`,
  `Papers.arxiv_2108_05643.counterexample_gradient_jump_neg_one`,
  `Papers.arxiv_2108_05643.counterexample_gradient_jump_one`,
  `Papers.arxiv_2108_05643.not_isRepresentable_counterexampleFunc`,
  `Papers.arxiv_2108_05643.exists_piecewiseAffine_not_isRepresentable`: Example 4.2 and its
  higher-dimensional corollary (`d₀ > 1`).

## Source correspondence

- `Parameter_space_arXiv.tex`, Section 4 (lines 722–782):
  - Definition 4.1 (lines 728–741): `unionBreaklines`, `IsBreaklineCell`,
    `IsPiecewiseAffineWithBreaklines`.
  - Example 4.2 and `d₀ > 1` remark (lines 743–782): `counterexampleFunc`,
    `counterexampleBreaklines`, `isPiecewiseAffineWithBreaklines_counterexample`,
    `counterexample_gradient_jump_neg_one`, `counterexample_gradient_jump_one`,
    `not_isRepresentable_counterexampleFunc`, `exists_piecewiseAffine_not_isRepresentable`.

## Formalization Notes

None.
-/

public section

open Filter Function Module Set Topology
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2108_05643

/-! ### Definition 4.1: Piecewise affine functions and hyperplane-breakline bridge -/

/-- Union `\bigcup_{i=1}^n S_i` of a family of affine hyperplanes in `\mathbb{R}^{d_0}`. -/
noncomputable def unionBreaklines {d₀ n : ℕ}
    (S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)) :
    Set (InputSpace d₀) :=
  ⋃ i : Fin n, (S i : Set (InputSpace d₀))

@[simp]
theorem mem_unionBreaklines_iff {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)} {x : InputSpace d₀} :
    x ∈ unionBreaklines S ↔ ∃ i : Fin n, x ∈ (S i : Set (InputSpace d₀)) := by
  simp [unionBreaklines]

/-- A cell of the breaklines `S_1, \dots, S_n` is a connected component of
`\mathbb{R}^{d_0} \setminus (S_1 \cup \dots \cup S_n)` (Definition 4.1, line 731). -/
def IsBreaklineCell {d₀ n : ℕ}
    (S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀))
    (C : Set (InputSpace d₀)) : Prop :=
  ∃ x ∉ unionBreaklines S, C = connectedComponentIn (unionBreaklines S)ᶜ x

@[simp]
theorem isBreaklineCell_iff {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {C : Set (InputSpace d₀)} :
    IsBreaklineCell S C ↔
      ∃ x ∉ unionBreaklines S, C = connectedComponentIn (unionBreaklines S)ᶜ x :=
  by rfl

/-- Definition 4.1 (lines 728–731): `f : \mathbb{R}^{d_0} \to \mathbb{R}` is piecewise affine with
breaklines `S_1, \dots, S_n` if `S_1, \dots, S_n` are distinct hyperplanes in `\mathbb{R}^{d_0}`,
`f` is continuous, and `f` is affine on each connected component (cell) of
`\mathbb{R}^{d_0} \setminus (S_1 \cup \dots \cup S_n)`. -/
def IsPiecewiseAffineWithBreaklines {d₀ n : ℕ}
    (S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀))
    (f : InputSpace d₀ → ℝ) : Prop :=
  Function.Injective S ∧ Continuous f ∧
    ∀ C : Set (InputSpace d₀), IsBreaklineCell S C →
      ∃ (a : InputSpace d₀) (b : ℝ), ∀ x ∈ C, f x = ⟪a, x⟫_ℝ + b

@[simp]
theorem isPiecewiseAffineWithBreaklines_iff {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {f : InputSpace d₀ → ℝ} :
    IsPiecewiseAffineWithBreaklines S f ↔
      Function.Injective S ∧ Continuous f ∧
        ∀ C : Set (InputSpace d₀), IsBreaklineCell S C →
          ∃ (a : InputSpace d₀) (b : ℝ), ∀ x ∈ C, f x = ⟪a, x⟫_ℝ + b :=
  by rfl

/-- Bundled `AffineHyperplane ℝ (InputSpace d₀)` associated with a nonzero normal `m` and offset
`o`, cutting out `breaklineHyperplane (m, o) = \{x : \langle m, x \rangle = o\}`. -/
noncomputable def affineHyperplaneOfBreakline {d₀ : ℕ} {m : InputSpace d₀} (hm : m ≠ 0) (o : ℝ) :
    HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀) :=
  HyperplaneArrangement.AffineHyperplane.mkOfDual
    (f := (innerSL ℝ m).toLinearMap)
    (fun h0 ↦ hm (inner_self_eq_zero.mp (LinearMap.congr_fun h0 m)))
    o

@[simp]
theorem mem_affineHyperplaneOfBreakline_iff {d₀ : ℕ} {m : InputSpace d₀} (hm : m ≠ 0) (o : ℝ)
    {x : InputSpace d₀} :
    x ∈ affineHyperplaneOfBreakline hm o ↔ ⟪m, x⟫_ℝ = o := by
  simp [affineHyperplaneOfBreakline]

@[simp]
theorem coe_affineHyperplaneOfBreakline {d₀ : ℕ} {m : InputSpace d₀} (hm : m ≠ 0) (o : ℝ) :
    (affineHyperplaneOfBreakline hm o : Set (InputSpace d₀)) = breaklineHyperplane (m, o) := by
  ext x; simp [SetLike.mem_coe, mem_breaklineHyperplane_iff]

@[simp]
theorem direction_affineHyperplaneOfBreakline {d₀ : ℕ} {m : InputSpace d₀} (hm : m ≠ 0)
    (o : ℝ) :
    (affineHyperplaneOfBreakline hm o).direction = (ℝ ∙ m)ᗮ := by
  rw [affineHyperplaneOfBreakline, HyperplaneArrangement.AffineHyperplane.direction_mkOfDual]
  ext v
  simp [LinearMap.mem_ker, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Canonical bridge between `HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)` and
oriented `Breakline d₀`: relative to any orientation cone `O`, every affine hyperplane `H` admits
a unique breakline pair `(m, o)` with `m \in O.unitSphere` and `(H : Set _) = breaklineHyperplane
(m, o)`. -/
theorem exists_unique_breakline_of_affineHyperplane {d₀ : ℕ} (O : OrientationCone d₀)
    (H : HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)) :
    ∃! B : Breakline d₀,
      B.1 ∈ O.unitSphere ∧ (H : Set (InputSpace d₀)) = breaklineHyperplane B := by
  obtain ⟨L, hLne, c, rfl⟩ := HyperplaneArrangement.exists_dual_eq_of_affineHyperplane H
  let w : InputSpace d₀ :=
    (InnerProductSpace.toDual ℝ (InputSpace d₀)).symm L.toContinuousLinearMap
  have hw_apply : ∀ x : InputSpace d₀, ⟪w, x⟫_ℝ = L x := fun x ↦ by
    change ⟪(InnerProductSpace.toDual ℝ (InputSpace d₀)).symm L.toContinuousLinearMap, x⟫_ℝ = L x
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hw_ne : w ≠ 0 := fun h0 ↦ hLne (LinearMap.ext fun x ↦ by rw [← hw_apply, h0]; simp)
  let B : Breakline d₀ := (O.posNormal w, O.offsetOf w (-c))
  have hset :
      (HyperplaneArrangement.AffineHyperplane.mkOfDual hLne c : Set (InputSpace d₀)) =
        breaklineHyperplane B := by
    ext x
    simp only [B, HyperplaneArrangement.AffineHyperplane.coe_mkOfDual, mem_ofPred_eq,
      mem_breaklineHyperplane_iff, OrientationCone.posNormal_def, OrientationCone.offsetOf_def,
      real_inner_smul_left, hw_apply x]
    have hfac : O.orient w / ‖w‖ ≠ 0 :=
      div_ne_zero (by rcases O.orient_eq_one_or_neg_one hw_ne with h | h <;> simp [h])
        (norm_ne_zero_iff.mpr hw_ne)
    exact ⟨fun hx ↦ by rw [hx]; ring, fun hx ↦ mul_left_cancel₀ hfac (by linarith)⟩
  refine ⟨B, ⟨O.posNormal_mem_unitSphere hw_ne, hset⟩, fun B' ⟨hB'_norm, hB'_eq⟩ ↦ ?_⟩
  exact eq_of_breaklineHyperplane_eq O hB'_norm (O.posNormal_mem_unitSphere hw_ne)
    (hB'_eq.symm.trans hset)

/-! ### Open sign-regions `\mathcal{C}(\sigma)` and cell characterization -/

/-- Open sign-region `\mathcal{C}(\sigma) = \{x : \sigma_k (\langle m_k, x \rangle - o_k) > 0\}`
determined by hyperplane normals `m`, offsets `o`, and sign vector `\sigma`. -/
def signCell {d₀ n : ℕ} (m : Fin n → InputSpace d₀) (o : Fin n → ℝ)
    (σ : Fin n → ℝ) : Set (InputSpace d₀) :=
  {x | ∀ k : Fin n, 0 < σ k * (⟪m k, x⟫_ℝ - o k)}

theorem signCell_def {d₀ n : ℕ} (m : Fin n → InputSpace d₀) (o σ : Fin n → ℝ) :
    signCell m o σ = {x | ∀ k : Fin n, 0 < σ k * (⟪m k, x⟫_ℝ - o k)} := by
  rfl

@[simp]
theorem mem_signCell_iff {d₀ n : ℕ} {m : Fin n → InputSpace d₀} {o σ : Fin n → ℝ}
    {x : InputSpace d₀} :
    x ∈ signCell m o σ ↔ ∀ k : Fin n, 0 < σ k * (⟪m k, x⟫_ℝ - o k) := by
  rfl

/-- Every sign-region `signCell m o σ` is open in `\mathbb{R}^{d_0}`. -/
theorem isOpen_signCell {d₀ n : ℕ} (m : Fin n → InputSpace d₀) (o σ : Fin n → ℝ) :
    IsOpen (signCell m o σ) := by
  have hEq : signCell m o σ = ⋂ k : Fin n, activeDomain (m k) (o k) (σ k) := by
    ext x; simp [signCell, mem_activeDomain_iff]
  rw [hEq]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_activeDomain (m k) (o k) (σ k)

/-- Every sign-region `signCell m o σ` is convex. -/
theorem convex_signCell {d₀ n : ℕ} (m : Fin n → InputSpace d₀) (o σ : Fin n → ℝ) :
    Convex ℝ (signCell m o σ) := by
  intro x hx y hy a b ha hb hab k
  have hval : σ k * (⟪m k, a • x + b • y⟫_ℝ - o k) =
      a * (σ k * (⟪m k, x⟫_ℝ - o k)) + b * (σ k * (⟪m k, y⟫_ℝ - o k)) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc σ k * (a * ⟪m k, x⟫_ℝ + b * ⟪m k, y⟫_ℝ - o k)
        = σ k * (a * ⟪m k, x⟫_ℝ + b * ⟪m k, y⟫_ℝ - (a + b) * o k) := by rw [hab, one_mul]
      _ = _ := by ring
  rw [hval]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_mul, zero_add]; exact mul_pos (by linarith) (hy k)
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx k)) (mul_nonneg hb (hy k).le)

private lemma signCell_subset_compl_union {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {m : Fin n → InputSpace d₀} {o : Fin n → ℝ}
    (hS : ∀ k : Fin n, (S k : Set (InputSpace d₀)) = breaklineHyperplane (m k, o k))
    (σ : Fin n → ℝ) :
    signCell m o σ ⊆ (unionBreaklines S)ᶜ := by
  intro x hx hmem
  obtain ⟨k, hxk⟩ := mem_unionBreaklines_iff.mp hmem
  rw [hS k, mem_breaklineHyperplane_iff] at hxk
  have hpos := hx k; rw [hxk, sub_self, mul_zero] at hpos
  exact lt_irrefl (0 : ℝ) hpos

private lemma connectedComponentIn_eq_signCell {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {m : Fin n → InputSpace d₀} {o : Fin n → ℝ}
    (hS : ∀ k : Fin n, (S k : Set (InputSpace d₀)) = breaklineHyperplane (m k, o k))
    {σ : Fin n → ℝ} {x : InputSpace d₀} (hx : x ∈ signCell m o σ) :
    connectedComponentIn (unionBreaklines S)ᶜ x = signCell m o σ := by
  refine Subset.antisymm ?_
    ((convex_signCell m o σ).isPreconnected.subset_connectedComponentIn hx
      (signCell_subset_compl_union hS σ))
  intro y hy k
  have hcont : Continuous fun z : InputSpace d₀ ↦ σ k * (⟪m k, z⟫_ℝ - o k) := by fun_prop
  have hpre : IsPreconnected
      ((fun z : InputSpace d₀ ↦ σ k * (⟪m k, z⟫_ℝ - o k)) ''
        connectedComponentIn (unionBreaklines S)ᶜ x) :=
    isPreconnected_connectedComponentIn.image _ hcont.continuousOn
  have hne0 : ∀ z ∈ connectedComponentIn (unionBreaklines S)ᶜ x,
      σ k * (⟪m k, z⟫_ℝ - o k) ≠ 0 := fun z hz ↦ by
    have hzk : ⟪m k, z⟫_ℝ ≠ o k := fun heq ↦
      connectedComponentIn_subset _ _ hz (mem_unionBreaklines_iff.mpr
        ⟨k, by rw [hS k, mem_breaklineHyperplane_iff]; exact heq⟩)
    have hσk : σ k ≠ 0 := fun h0 ↦ by
      have := hx k; rw [h0, zero_mul] at this; exact lt_irrefl _ this
    exact mul_ne_zero hσk (sub_ne_zero.mpr hzk)
  by_contra hnotpos
  have hy_lt : σ k * (⟪m k, y⟫_ℝ - o k) < 0 := lt_of_le_of_ne (not_lt.mp hnotpos) (hne0 y hy)
  obtain ⟨z, hz, hz0⟩ := hpre.Icc_subset ⟨y, hy, rfl⟩
    ⟨x, mem_connectedComponentIn (signCell_subset_compl_union hS σ hx), rfl⟩ ⟨hy_lt.le, (hx k).le⟩
  exact hne0 z hz hz0

/-- Every nonempty `signCell m o σ` is a connected component cell of the breaklines `S`. -/
theorem isBreaklineCell_of_signCell_nonempty {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {m : Fin n → InputSpace d₀} {o : Fin n → ℝ}
    (hS : ∀ k : Fin n, (S k : Set (InputSpace d₀)) = breaklineHyperplane (m k, o k))
    {σ : Fin n → ℝ} (hne : (signCell m o σ).Nonempty) :
    IsBreaklineCell S (signCell m o σ) := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, signCell_subset_compl_union hS σ hx, (connectedComponentIn_eq_signCell hS hx).symm⟩

/-- Every breakline cell `C` arises as `signCell m o σ` for some sign vector `σ ∈ {±1}^n`. -/
theorem exists_signCell_of_isBreaklineCell {d₀ n : ℕ}
    {S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀)}
    {m : Fin n → InputSpace d₀} {o : Fin n → ℝ}
    (hS : ∀ k : Fin n, (S k : Set (InputSpace d₀)) = breaklineHyperplane (m k, o k))
    {C : Set (InputSpace d₀)} (hC : IsBreaklineCell S C) :
    ∃ σ : Fin n → ℝ, IsOrientationVec σ ∧ C = signCell m o σ := by
  obtain ⟨x, hx, rfl⟩ := hC
  let σ : Fin n → ℝ := fun k ↦ Real.sign (⟪m k, x⟫_ℝ - o k)
  have hne : ∀ k : Fin n, ⟪m k, x⟫_ℝ - o k ≠ 0 := fun k h0 ↦
    hx (mem_unionBreaklines_iff.mpr
      ⟨k, by rw [hS k, mem_breaklineHyperplane_iff]; exact sub_eq_zero.mp h0⟩)
  have hσ : IsOrientationVec σ := isOrientationVec_iff.mpr fun k ↦
    (Real.sign_apply_eq_of_ne_zero _ (hne k)).symm
  exact ⟨σ, hσ, connectedComponentIn_eq_signCell hS fun k ↦
    Real.sign_mul_pos_of_ne_zero _ (hne k)⟩

/-- Points in the closure of `signCell m o σ` satisfy the non-strict sign inequalities
`0 ≤ σ k * (⟪m k, x⟫_ℝ - o k)`. -/
theorem nonneg_of_mem_closure_signCell {d₀ n : ℕ}
    {m : Fin n → InputSpace d₀} {o σ : Fin n → ℝ} {x : InputSpace d₀}
    (hx : x ∈ closure (signCell m o σ)) (k : Fin n) :
    0 ≤ σ k * (⟪m k, x⟫_ℝ - o k) := by
  have hclosed : IsClosed {z : InputSpace d₀ | 0 ≤ σ k * (⟪m k, z⟫_ℝ - o k)} :=
    isClosed_Ici.preimage
      (continuous_const.mul (((innerSL ℝ (m k)).continuous).sub continuous_const))
  exact hclosed.closure_subset_iff.mpr (fun z hz ↦ (hz k).le) hx

/-- A function agreeing with `x ↦ ⟪a, x⟫_ℝ + b` on an open set `U` has gradient `a` at every
point of `U`. -/
theorem hasGradientAt_of_eqOn_open {d₀ : ℕ} {f : InputSpace d₀ → ℝ} {U : Set (InputSpace d₀)}
    (hU : IsOpen U) {a : InputSpace d₀} {b : ℝ} (hEq : ∀ x ∈ U, f x = ⟪a, x⟫_ℝ + b)
    {x : InputSpace d₀} (hx : x ∈ U) :
    HasGradientAt f a x := by
  have haff : HasFDerivAt (fun y : InputSpace d₀ ↦ ⟪a, y⟫_ℝ + b)
      (InnerProductSpace.toDual ℝ (InputSpace d₀) a) x := by
    have hdual : innerSL ℝ a = InnerProductSpace.toDual ℝ (InputSpace d₀) a := by ext y; simp
    rw [← hdual]; exact (innerSL ℝ a).hasFDerivAt.add_const b
  exact hasGradientAt_iff_hasFDerivAt.mpr
    (haff.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hx) hEq))

/-! ### Example 4.2: Non-representable piecewise affine function for `d₀ > 1` -/

/-- Example 4.2 (lines 749–751): the piecewise affine function on `\mathbb{R}^2` given by
`0` if `|x| \ge |y|` and `\mathrm{sign}(x) = -\mathrm{sign}(y)` or `y = 0`; `y` if
`\mathrm{sign}(x) = \mathrm{sign}(y)`; and `x + y` otherwise. -/
noncomputable def counterexampleFunc (x : InputSpace 2) : ℝ :=
  if (|x 0| ≥ |x 1| ∧ Real.sign (x 0) = -Real.sign (x 1)) ∨ x 1 = 0 then 0
  else if Real.sign (x 0) = Real.sign (x 1) then x 1
  else x 0 + x 1

theorem counterexampleFunc_apply (x : InputSpace 2) :
    counterexampleFunc x =
      if (|x 0| ≥ |x 1| ∧ Real.sign (x 0) = -Real.sign (x 1)) ∨ x 1 = 0 then 0
      else if Real.sign (x 0) = Real.sign (x 1) then x 1
      else x 0 + x 1 :=
  by rfl

/-- Closed min-max identity for `counterexampleFunc`, showing continuity across all three
breaklines `\{x_0 = 0\}`, `\{x_1 = 0\}`, and `\{x_0 + x_1 = 0\}`. -/
theorem counterexampleFunc_eq_minmax (x : InputSpace 2) :
    counterexampleFunc x =
      if 0 ≤ x 1 then max 0 (min (x 1) (x 0 + x 1))
      else min 0 (max (x 1) (x 0 + x 1)) := by
  rw [counterexampleFunc_apply]
  rcases lt_trichotomy (x 1) 0 with hy | hy | hy
  · have hsy : Real.sign (x 1) = -1 := Real.sign_of_neg hy
    have habsy : |x 1| = -x 1 := abs_of_neg hy
    simp only [not_le.mpr hy, ↓reduceIte, hy.ne, or_false]
    rcases lt_trichotomy (x 0) 0 with hx | hx | hx
    · have h1 : ¬ (|x 0| ≥ |x 1| ∧ Real.sign (x 0) = -Real.sign (x 1)) := by
        rw [Real.sign_of_neg hx, hsy]; norm_num
      have h2 : Real.sign (x 0) = Real.sign (x 1) := by rw [Real.sign_of_neg hx, hsy]
      rw [ite_eq_right h1, ite_eq_left h2, max_eq_left (by linarith), min_eq_right hy.le]
    · have h1 : ¬ (|x 0| ≥ |x 1| ∧ Real.sign (x 0) = -Real.sign (x 1)) := by
        rw [hx, Real.sign_zero, hsy]; norm_num
      have h2 : Real.sign (x 0) ≠ Real.sign (x 1) := by rw [hx, Real.sign_zero, hsy]; norm_num
      rw [ite_eq_right h1, ite_eq_right h2, hx, zero_add, max_self, min_eq_right hy.le]
    · have h2 : Real.sign (x 0) ≠ Real.sign (x 1) := by
        rw [Real.sign_of_pos hx, hsy]; norm_num
      rw [max_eq_right (by linarith : x 1 ≤ x 0 + x 1)]
      by_cases hs : 0 ≤ x 0 + x 1
      · have h1 : |x 0| ≥ |x 1| ∧ Real.sign (x 0) = -Real.sign (x 1) := by
          rw [abs_of_pos hx, habsy, Real.sign_of_pos hx, hsy]; exact ⟨by linarith, by norm_num⟩
        rw [ite_eq_left h1, min_eq_left hs]
      · have h1 : ¬ (|x 0| ≥ |x 1| ∧ Real.sign (x 0) = -Real.sign (x 1)) := by
          rw [abs_of_pos hx, habsy]; intro h; linarith [h.1]
        rw [ite_eq_right h1, ite_eq_right h2, min_eq_right (le_of_not_ge hs)]
  · simp only [hy, le_refl, ↓reduceIte, or_true, add_zero]
    rcases le_total 0 (x 0) with hx | hx
    · rw [min_eq_left hx, max_self]
    · rw [min_eq_right hx, max_eq_left hx]
  · have hsy : Real.sign (x 1) = 1 := Real.sign_of_pos hy
    have habsy : |x 1| = x 1 := abs_of_pos hy
    simp only [hy.le, ↓reduceIte, hy.ne', or_false]
    rcases lt_trichotomy (x 0) 0 with hx | hx | hx
    · have h2 : Real.sign (x 0) ≠ Real.sign (x 1) := by
        rw [Real.sign_of_neg hx, hsy]; norm_num
      rw [min_eq_right (by linarith : x 0 + x 1 ≤ x 1)]
      by_cases hs : x 0 + x 1 ≤ 0
      · have h1 : |x 0| ≥ |x 1| ∧ Real.sign (x 0) = -Real.sign (x 1) := by
          rw [abs_of_neg hx, habsy, Real.sign_of_neg hx, hsy]; exact ⟨by linarith, by norm_num⟩
        rw [ite_eq_left h1, max_eq_left hs]
      · have h1 : ¬ (|x 0| ≥ |x 1| ∧ Real.sign (x 0) = -Real.sign (x 1)) := by
          rw [abs_of_neg hx, habsy]; intro h; linarith [h.1]
        rw [ite_eq_right h1, ite_eq_right h2, max_eq_right (le_of_not_ge hs)]
    · have h1 : ¬ (|x 0| ≥ |x 1| ∧ Real.sign (x 0) = -Real.sign (x 1)) := by
        rw [hx, Real.sign_zero, hsy]; norm_num
      have h2 : Real.sign (x 0) ≠ Real.sign (x 1) := by rw [hx, Real.sign_zero, hsy]; norm_num
      rw [ite_eq_right h1, ite_eq_right h2, hx, zero_add, min_self, max_eq_right hy.le]
    · have h1 : ¬ (|x 0| ≥ |x 1| ∧ Real.sign (x 0) = -Real.sign (x 1)) := by
        rw [Real.sign_of_pos hx, hsy]; norm_num
      have h2 : Real.sign (x 0) = Real.sign (x 1) := by rw [Real.sign_of_pos hx, hsy]
      rw [ite_eq_right h1, ite_eq_left h2, min_eq_left (by linarith), max_eq_right hy.le]

/-- Continuity of `counterexampleFunc`. -/
theorem continuous_counterexampleFunc : Continuous counterexampleFunc := by
  have hEq : counterexampleFunc = fun x : InputSpace 2 ↦
      if 0 ≤ x 1 then max 0 (min (x 1) (x 0 + x 1))
      else min 0 (max (x 1) (x 0 + x 1)) := funext counterexampleFunc_eq_minmax
  rw [hEq]
  have h0 : Continuous fun x : InputSpace 2 ↦ x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun x : InputSpace 2 ↦ x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hf1 : Continuous fun x : InputSpace 2 ↦ max (0 : ℝ) (min (x 1) (x 0 + x 1)) :=
    continuous_const.max (h1.min (h0.add h1))
  have hf2 : Continuous fun x : InputSpace 2 ↦ min (0 : ℝ) (max (x 1) (x 0 + x 1)) :=
    continuous_const.min (h1.max (h0.add h1))
  have hcov : {x : InputSpace 2 | 0 ≤ x 1} ∪ {x : InputSpace 2 | x 1 ≤ 0} = Set.univ := by
    ext x; simp [le_total]
  have hc1 : ContinuousOn (fun x : InputSpace 2 ↦ if 0 ≤ x 1 then max 0 (min (x 1) (x 0 + x 1))
      else min 0 (max (x 1) (x 0 + x 1))) {x | 0 ≤ x 1} :=
    hf1.continuousOn.congr fun x hx ↦ by simp [show 0 ≤ x 1 from hx]
  have hc2 : ContinuousOn (fun x : InputSpace 2 ↦ if 0 ≤ x 1 then max 0 (min (x 1) (x 0 + x 1))
      else min 0 (max (x 1) (x 0 + x 1))) {x | x 1 ≤ 0} :=
    hf2.continuousOn.congr fun x hx ↦ by
      have hx' : x 1 ≤ 0 := hx
      by_cases hge : 0 ≤ x 1
      · have hx1 : x 1 = 0 := le_antisymm hx' hge
        simp only [hx1, add_zero, le_refl, ↓reduceIte]
        rcases le_total 0 (x 0) with hx0 | hx0
        · rw [min_eq_left hx0, max_eq_right hx0, max_self, min_eq_left hx0]
        · rw [min_eq_right hx0, max_eq_left hx0, min_self]
      · simp [hge]
  rw [← continuousOn_univ, ← hcov]
  exact hc1.union_of_isClosed hc2 (isClosed_Ici.preimage h1) (isClosed_Iic.preimage h1)

private def ceNormals : Fin 3 → InputSpace 2 :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]

private lemma ceNormals_ne_zero (i : Fin 3) : ceNormals i ≠ 0 := by
  fin_cases i <;> intro h
  · have := congrArg (fun v : InputSpace 2 ↦ v 0) h; simp [ceNormals] at this
  · have := congrArg (fun v : InputSpace 2 ↦ v 1) h; simp [ceNormals] at this
  · have := congrArg (fun v : InputSpace 2 ↦ v 0) h; simp [ceNormals] at this

private lemma inner_ceNormals_0 (x : InputSpace 2) : ⟪ceNormals 0, x⟫_ℝ = x 0 := by
  simp [ceNormals, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]

private lemma inner_ceNormals_1 (x : InputSpace 2) : ⟪ceNormals 1, x⟫_ℝ = x 1 := by
  simp [ceNormals, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]

private lemma inner_ceNormals_2 (x : InputSpace 2) : ⟪ceNormals 2, x⟫_ℝ = x 0 + x 1 := by
  simp [ceNormals, EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]

/-- The three distinct breaklines `\{x_0 = 0\}`, `\{x_1 = 0\}`, and `\{x_0 + x_1 = 0\}` of
Example 4.2 in `\mathbb{R}^2`. -/
noncomputable def counterexampleBreaklines :
    Fin 3 → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace 2) :=
  fun i ↦ affineHyperplaneOfBreakline (ceNormals_ne_zero i) 0

/-- The three breaklines of `counterexampleBreaklines` are pairwise distinct. -/
theorem counterexampleBreaklines_injective : Function.Injective counterexampleBreaklines := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have := (SetLike.ext_iff.mp hij (WithLp.toLp 2 ![0, 1])).mp
      (by simp [counterexampleBreaklines, inner_ceNormals_0])
    simp [counterexampleBreaklines, inner_ceNormals_1] at this
  · exfalso
    have := (SetLike.ext_iff.mp hij (WithLp.toLp 2 ![0, 1])).mp
      (by simp [counterexampleBreaklines, inner_ceNormals_0])
    simp [counterexampleBreaklines, inner_ceNormals_2] at this
  · exfalso
    have := (SetLike.ext_iff.mp hij (WithLp.toLp 2 ![1, 0])).mp
      (by simp [counterexampleBreaklines, inner_ceNormals_1])
    simp [counterexampleBreaklines, inner_ceNormals_0] at this
  · rfl
  · exfalso
    have := (SetLike.ext_iff.mp hij (WithLp.toLp 2 ![1, 0])).mp
      (by simp [counterexampleBreaklines, inner_ceNormals_1])
    simp [counterexampleBreaklines, inner_ceNormals_2] at this
  · exfalso
    have := (SetLike.ext_iff.mp hij (WithLp.toLp 2 ![1, -1])).mp
      (by simp [counterexampleBreaklines, inner_ceNormals_2])
    simp [counterexampleBreaklines, inner_ceNormals_0] at this
  · exfalso
    have := (SetLike.ext_iff.mp hij (WithLp.toLp 2 ![1, -1])).mp
      (by simp [counterexampleBreaklines, inner_ceNormals_2])
    simp [counterexampleBreaklines, inner_ceNormals_1] at this
  · rfl

/-- `counterexampleFunc` is piecewise affine with breaklines `counterexampleBreaklines`. -/
theorem isPiecewiseAffineWithBreaklines_counterexample :
    IsPiecewiseAffineWithBreaklines counterexampleBreaklines counterexampleFunc := by
  refine ⟨counterexampleBreaklines_injective, continuous_counterexampleFunc, ?_⟩
  intro C hC
  have hS : ∀ k : Fin 3, (counterexampleBreaklines k : Set (InputSpace 2)) =
      breaklineHyperplane (ceNormals k, 0) :=
    fun k ↦ coe_affineHyperplaneOfBreakline (ceNormals_ne_zero k) 0
  obtain ⟨σ, hσ, rfl⟩ := exists_signCell_of_isBreaklineCell hS hC
  rw [isOrientationVec_iff] at hσ
  rcases hσ 1 with h1 | h1
  · rcases hσ 0 with h0 | h0
    · refine ⟨ceNormals 1, 0, fun x hx ↦ ?_⟩
      have hx0 : 0 < x 0 := by simpa [h0, inner_ceNormals_0] using hx 0
      have hx1 : 0 < x 1 := by simpa [h1, inner_ceNormals_1] using hx 1
      rw [counterexampleFunc_eq_minmax, inner_ceNormals_1, add_zero]
      simp only [hx1.le, ↓reduceIte, min_eq_left (by linarith : x 1 ≤ x 0 + x 1),
        max_eq_right hx1.le]
    · rcases hσ 2 with h2 | h2
      · refine ⟨ceNormals 2, 0, fun x hx ↦ ?_⟩
        have hx0 : x 0 < 0 := by
          have := hx 0; simp only [h0, inner_ceNormals_0, sub_zero] at this; linarith
        have hx1 : 0 < x 1 := by simpa [h1, inner_ceNormals_1] using hx 1
        have hx2 : 0 < x 0 + x 1 := by simpa [h2, inner_ceNormals_2] using hx 2
        rw [counterexampleFunc_eq_minmax, inner_ceNormals_2, add_zero]
        simp only [hx1.le, ↓reduceIte, min_eq_right (by linarith : x 0 + x 1 ≤ x 1),
          max_eq_right hx2.le]
      · refine ⟨0, 0, fun x hx ↦ ?_⟩
        have hx1 : 0 < x 1 := by simpa [h1, inner_ceNormals_1] using hx 1
        have hx2 : x 0 + x 1 < 0 := by
          have := hx 2; simp only [h2, inner_ceNormals_2, sub_zero] at this; linarith
        rw [counterexampleFunc_eq_minmax]
        simp only [hx1.le, ↓reduceIte, min_eq_right (by linarith : x 0 + x 1 ≤ x 1),
          max_eq_left hx2.le, inner_zero_left, add_zero]
  · rcases hσ 0 with h0 | h0
    · rcases hσ 2 with h2 | h2
      · refine ⟨0, 0, fun x hx ↦ ?_⟩
        have hx1 : x 1 < 0 := by
          have := hx 1; simp only [h1, inner_ceNormals_1, sub_zero] at this; linarith
        have hx2 : 0 < x 0 + x 1 := by simpa [h2, inner_ceNormals_2] using hx 2
        rw [counterexampleFunc_eq_minmax]
        simp only [not_le.mpr hx1, ↓reduceIte, max_eq_right (by linarith : x 1 ≤ x 0 + x 1),
          min_eq_left hx2.le, inner_zero_left, add_zero]
      · refine ⟨ceNormals 2, 0, fun x hx ↦ ?_⟩
        have hx0 : 0 < x 0 := by simpa [h0, inner_ceNormals_0] using hx 0
        have hx1 : x 1 < 0 := by
          have := hx 1; simp only [h1, inner_ceNormals_1, sub_zero] at this; linarith
        have hx2 : x 0 + x 1 < 0 := by
          have := hx 2; simp only [h2, inner_ceNormals_2, sub_zero] at this; linarith
        rw [counterexampleFunc_eq_minmax, inner_ceNormals_2, add_zero]
        simp only [not_le.mpr hx1, ↓reduceIte, max_eq_right (by linarith : x 1 ≤ x 0 + x 1),
          min_eq_right hx2.le]
    · refine ⟨ceNormals 1, 0, fun x hx ↦ ?_⟩
      have hx0 : x 0 < 0 := by
        have := hx 0; simp only [h0, inner_ceNormals_0, sub_zero] at this; linarith
      have hx1 : x 1 < 0 := by
        have := hx 1; simp only [h1, inner_ceNormals_1, sub_zero] at this; linarith
      rw [counterexampleFunc_eq_minmax, inner_ceNormals_1, add_zero]
      simp only [not_le.mpr hx1, ↓reduceIte, max_eq_left (by linarith : x 0 + x 1 ≤ x 1),
        min_eq_right hx1.le]

/-- Vertical gradient limits of `counterexampleFunc` at `(x₀, 0)` for `x₀ < 0`. -/
private lemma counterexample_gradient_limits_neg {x₀ : ℝ} (hx₀ : x₀ < 0) :
    Tendsto (fun y : ℝ ↦ ∇ counterexampleFunc (WithLp.toLp 2 ![x₀, y])) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y : ℝ ↦ ∇ counterexampleFunc (WithLp.toLp 2 ![x₀, y]))
      (𝓝[<] 0) (𝓝 (WithLp.toLp 2 ![0, 1])) := by
  have h0 : Continuous fun z : InputSpace 2 ↦ z 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun z : InputSpace 2 ↦ z 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < -x₀)] with y hy
    let U : Set (InputSpace 2) := {z | z 0 < 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 0}
    have hU : IsOpen U := (isOpen_Iio.preimage h0).inter
      ((isOpen_Ioi.preimage h1).inter (isOpen_Iio.preimage (h0.add h1)))
    have hp : WithLp.toLp 2 ![x₀, y] ∈ U :=
      ⟨hx₀, hy.1, by change x₀ + y < 0; linarith [hy.2]⟩
    have hEq : ∀ z ∈ U, counterexampleFunc z = ⟪(0 : InputSpace 2), z⟫_ℝ + 0 := fun z hz ↦ by
      rw [counterexampleFunc_eq_minmax]
      simp only [hz.2.1.le, ↓reduceIte, min_eq_right (by linarith [hz.1, hz.2.1] : z 0 + z 1 ≤ z 1),
        max_eq_left hz.2.2.le, inner_zero_left, add_zero]
    exact (hasGradientAt_of_eqOn_open hU hEq hp).gradient.symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y < 0 := hy
    let U : Set (InputSpace 2) := {z | z 0 < 0 ∧ z 1 < 0}
    have hU : IsOpen U := (isOpen_Iio.preimage h0).inter (isOpen_Iio.preimage h1)
    have hp : WithLp.toLp 2 ![x₀, y] ∈ U := ⟨hx₀, hy'⟩
    have hEq : ∀ z ∈ U, counterexampleFunc z = ⟪WithLp.toLp 2 ![(0 : ℝ), 1], z⟫_ℝ + 0 :=
      fun z hz ↦ by
        rw [counterexampleFunc_eq_minmax]
        change (if 0 ≤ z 1 then _ else _) = ⟪ceNormals 1, z⟫_ℝ + 0
        rw [inner_ceNormals_1, add_zero]
        simp only [not_le.mpr hz.2, ↓reduceIte,
          max_eq_left (by linarith [hz.1] : z 0 + z 1 ≤ z 1), min_eq_right hz.2.le]
    exact (hasGradientAt_of_eqOn_open hU hEq hp).gradient.symm

private lemma counterexample_gradient_limits_pos {x₀ : ℝ} (hx₀ : 0 < x₀) :
    Tendsto (fun y : ℝ ↦ ∇ counterexampleFunc (WithLp.toLp 2 ![x₀, y]))
      (𝓝[>] 0) (𝓝 (WithLp.toLp 2 ![0, 1])) ∧
    Tendsto (fun y : ℝ ↦ ∇ counterexampleFunc (WithLp.toLp 2 ![x₀, y])) (𝓝[<] 0) (𝓝 0) := by
  have h0 : Continuous fun z : InputSpace 2 ↦ z 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun z : InputSpace 2 ↦ z 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y := hy
    let U : Set (InputSpace 2) := {z | 0 < z 0 ∧ 0 < z 1}
    have hU : IsOpen U := (isOpen_Ioi.preimage h0).inter (isOpen_Ioi.preimage h1)
    have hp : WithLp.toLp 2 ![x₀, y] ∈ U := ⟨hx₀, hy'⟩
    have hEq : ∀ z ∈ U, counterexampleFunc z = ⟪WithLp.toLp 2 ![(0 : ℝ), 1], z⟫_ℝ + 0 :=
      fun z hz ↦ by
        rw [counterexampleFunc_eq_minmax]
        change (if 0 ≤ z 1 then _ else _) = ⟪ceNormals 1, z⟫_ℝ + 0
        rw [inner_ceNormals_1, add_zero]
        simp only [hz.2.le, ↓reduceIte, min_eq_left (by linarith [hz.1] : z 1 ≤ z 0 + z 1),
          max_eq_right hz.2.le]
    exact (hasGradientAt_of_eqOn_open hU hEq hp).gradient.symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -x₀ < 0)] with y hy
    let U : Set (InputSpace 2) := {z | 0 < z 0 ∧ z 1 < 0 ∧ 0 < z 0 + z 1}
    have hU : IsOpen U := (isOpen_Ioi.preimage h0).inter
      ((isOpen_Iio.preimage h1).inter (isOpen_Ioi.preimage (h0.add h1)))
    have hp : WithLp.toLp 2 ![x₀, y] ∈ U :=
      ⟨hx₀, hy.2, by change 0 < x₀ + y; linarith [hy.1]⟩
    have hEq : ∀ z ∈ U, counterexampleFunc z = ⟪(0 : InputSpace 2), z⟫_ℝ + 0 := fun z hz ↦ by
      rw [counterexampleFunc_eq_minmax]
      simp only [not_le.mpr hz.2.1, ↓reduceIte,
        max_eq_right (by linarith [hz.1, hz.2.1] : z 1 ≤ z 0 + z 1),
        min_eq_left hz.2.2.le, inner_zero_left, add_zero]
    exact (hasGradientAt_of_eqOn_open hU hEq hp).gradient.symm

/-- Example 4.2 gradient jump at `(-1, 0)` (line 760):
`\lim_{y \searrow 0} \nabla f(-1, y) = (0, 0)^T` and
`\lim_{y \nearrow 0} \nabla f(-1, y) = (0, 1)^T`, yielding difference `(0, -1)^T`. -/
theorem counterexample_gradient_jump_neg_one :
    Tendsto (fun y : ℝ ↦ ∇ counterexampleFunc (WithLp.toLp 2 ![-1, y])) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y : ℝ ↦ ∇ counterexampleFunc (WithLp.toLp 2 ![-1, y]))
      (𝓝[<] 0) (𝓝 (WithLp.toLp 2 ![0, 1])) :=
  counterexample_gradient_limits_neg (by norm_num)

/-- Example 4.2 gradient jump at `(1, 0)` (line 760):
`\lim_{y \searrow 0} \nabla f(1, y) = (0, 1)^T` and
`\lim_{y \nearrow 0} \nabla f(1, y) = (0, 0)^T`, yielding difference `(0, 1)^T`. -/
theorem counterexample_gradient_jump_one :
    Tendsto (fun y : ℝ ↦ ∇ counterexampleFunc (WithLp.toLp 2 ![1, y]))
      (𝓝[>] 0) (𝓝 (WithLp.toLp 2 ![0, 1])) ∧
    Tendsto (fun y : ℝ ↦ ∇ counterexampleFunc (WithLp.toLp 2 ![1, y])) (𝓝[<] 0) (𝓝 0) :=
  counterexample_gradient_limits_pos (by norm_num)

/-- Vertical gradient jump of any shallow ReLU network on `\mathbb{R}^2` across `\{y = 0\}` at
`(x₀, 0)` avoiding all other breaklines equals a fixed multiple of `e_2 = (0, 1)` independent of
`x₀` (Example 4.2, lines 754–762). -/
private lemma response_gradient_jump_at_axis {d₁ : ℕ} (W : ParamSpace 2 d₁)
    (O : OrientationCone 2) {B₀ : Breakline 2}
    (hB₀_eq : breaklineHyperplane B₀ = {z : InputSpace 2 | z 1 = 0})
    {x₀ : ℝ} (hx₀ : ∀ B ∈ networkBreaklines O W, B ≠ B₀ →
      WithLp.toLp 2 ![x₀, 0] ∉ breaklineHyperplane B) :
    ∃ g : InputSpace 2,
      Tendsto (fun y : ℝ ↦ ∇ (response W) (WithLp.toLp 2 ![x₀, y])) (𝓝[>] 0)
        (𝓝 (g + (if 0 < B₀.1 1 then effectiveKink O W B₀ else 0) • B₀.1)) ∧
      Tendsto (fun y : ℝ ↦ ∇ (response W) (WithLp.toLp 2 ![x₀, y])) (𝓝[<] 0)
        (𝓝 (g + (if B₀.1 1 < 0 then effectiveKink O W B₀ else 0) • B₀.1)) := by
  classical
  have hB₀_0 : B₀.1 0 = 0 ∧ B₀.2 = 0 := by
    have h0 : (0 : InputSpace 2) ∈ breaklineHyperplane B₀ := by rw [hB₀_eq]; simp
    have h1 : WithLp.toLp 2 ![1, (0 : ℝ)] ∈ breaklineHyperplane B₀ := by rw [hB₀_eq]; simp
    rw [mem_breaklineHyperplane_iff, inner_zero_right] at h0
    rw [mem_breaklineHyperplane_iff, ← h0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two] at h1
    exact ⟨by simpa [Matrix.vecHead, Matrix.vecTail] using h1, h0.symm⟩
  have hB₀_inner : ∀ z : InputSpace 2, ⟪B₀.1, z⟫_ℝ - B₀.2 = B₀.1 1 * z 1 := fun z ↦ by
    rw [hB₀_0.2, sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, hB₀_0.1, mul_zero, zero_add, mul_comm]
  have hB₀_1_ne : B₀.1 1 ≠ 0 := by
    intro h0
    have hmem : WithLp.toLp 2 ![0, (1 : ℝ)] ∈ breaklineHyperplane B₀ := by
      rw [mem_breaklineHyperplane_iff, ← sub_eq_zero, hB₀_inner, h0, zero_mul]
    rw [hB₀_eq] at hmem; simp at hmem
  obtain ⟨a, b, hdecomp⟩ := exists_affine_decomp_response O W
  let P := networkBreaklines O W
  let Pother := P.erase B₀
  let g : InputSpace 2 :=
    a + ∑ B ∈ Pother, if 0 < ⟪B.1, WithLp.toLp 2 ![x₀, 0]⟫_ℝ - B.2
      then effectiveKink O W B • B.1 else 0
  let Uother : Set (InputSpace 2) :=
    ⋂ B ∈ Pother,
      if 0 < ⟪B.1, WithLp.toLp 2 ![x₀, 0]⟫_ℝ - B.2
      then {z | 0 < ⟪B.1, z⟫_ℝ - B.2} else {z | ⟪B.1, z⟫_ℝ - B.2 < 0}
  have hUother_open : IsOpen Uother := isOpen_biInter_finset fun B _ ↦ by
    have hcont : Continuous fun z : InputSpace 2 ↦ ⟪B.1, z⟫_ℝ - B.2 :=
      ((innerSL ℝ B.1).continuous).sub continuous_const
    split_ifs <;> [exact isOpen_Ioi.preimage hcont; exact isOpen_Iio.preimage hcont]
  have hx₀_mem : WithLp.toLp 2 ![x₀, 0] ∈ Uother := by
    simp only [Uother, mem_iInter]
    intro B hB
    have hnot : ⟪B.1, WithLp.toLp 2 ![x₀, 0]⟫_ℝ ≠ B.2 := by
      simpa [mem_breaklineHyperplane_iff] using
        hx₀ B (Finset.mem_erase.mp hB).2 (Finset.mem_erase.mp hB).1
    split_ifs with hpos
    · exact hpos
    · exact lt_of_le_of_ne (not_lt.mp hpos) (sub_ne_zero.mpr hnot)
  have hcont_path : Continuous fun y : ℝ ↦ WithLp.toLp 2 ![x₀, y] := by
    have hpi : Continuous fun y : ℝ ↦ (![x₀, y] : Fin 2 → ℝ) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.continuous.comp hpi
  have hev_U : ∀ᶠ y in 𝓝 (0 : ℝ), WithLp.toLp 2 ![x₀, y] ∈ Uother :=
    hcont_path.continuousAt.preimage_mem_nhds (hUother_open.mem_nhds hx₀_mem)
  have hside : ∀ (pos : Bool),
      ∃ c : ℝ, ∀ z ∈ Uother ∩ (if pos then {z : InputSpace 2 | 0 < z 1} else {z | z 1 < 0}),
        response W z =
          ⟪g + (if (if pos then 0 < B₀.1 1 else B₀.1 1 < 0)
            then effectiveKink O W B₀ else 0) • B₀.1, z⟫_ℝ + c := fun pos ↦ by
    refine ⟨b + ∑ B ∈ Pother, if 0 < ⟪B.1, WithLp.toLp 2 ![x₀, 0]⟫_ℝ - B.2
        then -(effectiveKink O W B * B.2) else 0, fun z ⟨hzU, hz1⟩ ↦ ?_⟩
    rw [hdecomp z]
    have hother : (∑ B ∈ Pother, effectiveKink O W B * Real.relu (⟪B.1, z⟫_ℝ - B.2)) =
        ∑ B ∈ Pother, if 0 < ⟪B.1, WithLp.toLp 2 ![x₀, 0]⟫_ℝ - B.2
          then effectiveKink O W B * (⟪B.1, z⟫_ℝ - B.2) else 0 :=
      Finset.sum_congr rfl fun B hB ↦ by
        have hBz := mem_iInter₂.mp hzU B hB
        split_ifs at hBz ⊢ with hpos
        · rw [Real.relu_of_nonneg hBz.le]
        · rw [Real.relu_of_nonpos hBz.le, mul_zero]
    have hB₀_term : (if B₀ ∈ P then effectiveKink O W B₀ * Real.relu (⟪B₀.1, z⟫_ℝ - B₀.2) else 0) =
        (if (if pos then 0 < B₀.1 1 else B₀.1 1 < 0) then effectiveKink O W B₀ else 0) *
          ⟪B₀.1, z⟫_ℝ := by
      have hinner' : ⟪B₀.1, z⟫_ℝ = B₀.1 1 * z 1 := by
        have := hB₀_inner z; rw [hB₀_0.2, sub_zero] at this; exact this
      by_cases hB₀P : B₀ ∈ P
      · rw [ite_eq_left hB₀P, hB₀_inner, hinner']
        cases pos <;> rcases lt_or_gt_of_ne hB₀_1_ne with hneg | hpos
        · have hz1' : z 1 < 0 := hz1
          simp only [Bool.false_eq_true, ↓reduceIte, hneg,
            Real.relu_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hneg.le hz1'.le)]
        · have hz1' : z 1 < 0 := hz1
          simp only [Bool.false_eq_true, ↓reduceIte, not_lt.mpr hpos.le, zero_mul,
            Real.relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le hz1'.le), mul_zero]
        · have hz1' : 0 < z 1 := hz1
          simp only [↓reduceIte, not_lt.mpr hneg.le, zero_mul,
            Real.relu_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hneg.le hz1'.le), mul_zero]
        · have hz1' : 0 < z 1 := hz1
          simp only [↓reduceIte, hpos, Real.relu_of_nonneg (mul_nonneg hpos.le hz1'.le)]
      · rw [ite_eq_right hB₀P, effectiveKink_eq_zero_of_notMem O W hB₀P]
        split_ifs <;> simp
    have hP_split : (∑ B ∈ P, effectiveKink O W B * Real.relu (⟪B.1, z⟫_ℝ - B.2)) =
        (if B₀ ∈ P then effectiveKink O W B₀ * Real.relu (⟪B₀.1, z⟫_ℝ - B₀.2) else 0) +
        ∑ B ∈ Pother, effectiveKink O W B * Real.relu (⟪B.1, z⟫_ℝ - B.2) := by
      by_cases hB₀P : B₀ ∈ P
      · rw [ite_eq_left hB₀P, ← Finset.add_sum_erase P _ hB₀P]
      · rw [ite_eq_right hB₀P, zero_add, show Pother = P from Finset.erase_eq_of_notMem hB₀P]
    rw [hP_split, hB₀_term, hother, inner_add_left, real_inner_smul_left]
    simp only [g, inner_add_left, sum_inner]
    have hinner_sum :
        (∑ B ∈ Pother, ⟪if 0 < ⟪B.1, WithLp.toLp 2 ![x₀, 0]⟫_ℝ - B.2
          then effectiveKink O W B • B.1 else 0, z⟫_ℝ) +
        (∑ B ∈ Pother, if 0 < ⟪B.1, WithLp.toLp 2 ![x₀, 0]⟫_ℝ - B.2
          then -(effectiveKink O W B * B.2) else 0) =
        ∑ B ∈ Pother, if 0 < ⟪B.1, WithLp.toLp 2 ![x₀, 0]⟫_ℝ - B.2
          then effectiveKink O W B * (⟪B.1, z⟫_ℝ - B.2) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      split_ifs
      · rw [real_inner_smul_left]; ring
      · simp
    linarith [hinner_sum]
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hside true
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hev_U, self_mem_nhdsWithin] with y hyU hy0
    have hopen := hUother_open.inter
      (isOpen_Ioi (a := (0 : ℝ)).preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
    exact (hasGradientAt_of_eqOn_open hopen
      (fun z hz ↦ by simpa using hc z hz) ⟨hyU, hy0⟩).gradient.symm
  · obtain ⟨c, hc⟩ := hside false
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hev_U, self_mem_nhdsWithin] with y hyU hy0
    have hopen := hUother_open.inter
      (isOpen_Iio (a := (0 : ℝ)).preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
    exact (hasGradientAt_of_eqOn_open hopen
      (fun z hz ↦ by simpa using hc z hz) ⟨hyU, hy0⟩).gradient.symm

/-- Example 4.2 (lines 746–762): `counterexampleFunc` cannot be represented as the realization
function of any shallow ReLU network. -/
theorem not_isRepresentable_counterexampleFunc : ¬ IsRepresentable counterexampleFunc := by
  classical
  rw [isRepresentable_iff]
  rintro ⟨d₁, W, hW⟩
  let O := standardOrientationCone 2
  obtain ⟨B₀, ⟨hB₀_norm, hB₀_set⟩, _⟩ :=
    exists_unique_breakline_of_affineHyperplane O (counterexampleBreaklines 1)
  have hB₀_eq : breaklineHyperplane B₀ = {z : InputSpace 2 | z 1 = 0} := by
    rw [← hB₀_set, counterexampleBreaklines, coe_affineHyperplaneOfBreakline]
    ext z; simp [mem_breaklineHyperplane_iff, inner_ceNormals_1]
  have hex_x : ∀ (a b : ℝ), a < b → ∃ x₀ ∈ Set.Ioo a b,
      ∀ B ∈ networkBreaklines O W, B ≠ B₀ →
        WithLp.toLp 2 ![x₀, 0] ∉ breaklineHyperplane B := by
    intro a b hab
    let badX : Finset ℝ := ((networkBreaklines O W).erase B₀).image fun B ↦ B.2 / B.1 0
    obtain ⟨x₀, hx₀_Ioo, hx₀_bad⟩ := ((Set.Ioo_infinite hab).sdiff badX.finite_toSet).nonempty
    refine ⟨x₀, hx₀_Ioo, fun B hBP hBne hmem ↦ ?_⟩
    rw [mem_breaklineHyperplane_iff] at hmem
    have hinner : ⟪B.1, WithLp.toLp 2 ![x₀, 0]⟫_ℝ = B.1 0 * x₀ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail, mul_comm]
    rw [hinner] at hmem
    by_cases hB0 : B.1 0 = 0
    · have hB2 : B.2 = 0 := by rw [← hmem, hB0, zero_mul]
      have hBnorm : B.1 ∈ O.unitSphere := mem_unitSphere_of_mem_networkBreaklines O W hBP
      have hB1_ne : B.1 1 ≠ 0 := by
        intro h1
        apply O.ne_zero_of_mem_unitSphere hBnorm
        ext k; fin_cases k <;> assumption
      have hBeq : breaklineHyperplane B = breaklineHyperplane B₀ := by
        rw [hB₀_eq]; ext z
        simp only [mem_breaklineHyperplane_iff, hB2, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct, Fin.sum_univ_two, hB0, mul_zero, zero_add, mem_ofPred_eq,
          mul_eq_zero, hB1_ne, or_false]
      exact hBne (eq_of_breaklineHyperplane_eq O hBnorm hB₀_norm hBeq)
    · exact hx₀_bad (Finset.mem_image.mpr
        ⟨B, Finset.mem_erase.mpr ⟨hBne, hBP⟩, (div_eq_iff hB0).mpr (by linarith)⟩)
  obtain ⟨xneg, hxneg_Ioo, hxneg_off⟩ := hex_x (-2) (-1 / 2) (by norm_num)
  obtain ⟨xpos, hxpos_Ioo, hxpos_off⟩ := hex_x (1 / 2) 2 (by norm_num)
  obtain ⟨gneg, hgneg_gt, hgneg_lt⟩ := response_gradient_jump_at_axis W O hB₀_eq hxneg_off
  obtain ⟨gpos, hgpos_gt, hgpos_lt⟩ := response_gradient_jump_at_axis W O hB₀_eq hxpos_off
  rw [hW] at hgneg_gt hgneg_lt hgpos_gt hgpos_lt
  obtain ⟨hce_neg_gt, hce_neg_lt⟩ := counterexample_gradient_limits_neg (by linarith [hxneg_Ioo.2])
  obtain ⟨hce_pos_gt, hce_pos_lt⟩ := counterexample_gradient_limits_pos (by linarith [hxpos_Ioo.1])
  have h1 := tendsto_nhds_unique hgneg_gt hce_neg_gt
  have h2 := tendsto_nhds_unique hgneg_lt hce_neg_lt
  have h3 := tendsto_nhds_unique hgpos_gt hce_pos_gt
  have h4 := tendsto_nhds_unique hgpos_lt hce_pos_lt
  have hjump_eq : (0 : InputSpace 2) - WithLp.toLp 2 ![0, 1] =
      WithLp.toLp 2 ![0, 1] - (0 : InputSpace 2) := by
    calc (0 : InputSpace 2) - WithLp.toLp 2 ![0, 1]
        = (gneg + (if 0 < B₀.1 1 then effectiveKink O W B₀ else 0) • B₀.1) -
            (gneg + (if B₀.1 1 < 0 then effectiveKink O W B₀ else 0) • B₀.1) := by
          rw [h1, h2]
      _ = (gpos + (if 0 < B₀.1 1 then effectiveKink O W B₀ else 0) • B₀.1) -
            (gpos + (if B₀.1 1 < 0 then effectiveKink O W B₀ else 0) • B₀.1) := by
          abel
      _ = WithLp.toLp 2 ![0, 1] - (0 : InputSpace 2) := by rw [h3, h4]
  have hcoord := congrArg (fun v : InputSpace 2 ↦ v 1) hjump_eq
  simp at hcoord
  linarith

/-- Corollary of Example 4.2 (line 743): for every dimension `d₀ > 1`, there exist hyperplanes
`S_1, \dots, S_n` and a continuous piecewise affine function `f : \mathbb{R}^{d_0} \to \mathbb{R}`
with breaklines `S_1, \dots, S_n` that is not representable by any shallow ReLU network. -/
theorem exists_piecewiseAffine_not_isRepresentable {d₀ : ℕ} (hd₀ : 1 < d₀) :
    ∃ (n : ℕ) (S : Fin n → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀))
      (f : InputSpace d₀ → ℝ),
      IsPiecewiseAffineWithBreaklines S f ∧ ¬ IsRepresentable f := by
  let proj2 : InputSpace d₀ →L[ℝ] InputSpace 2 :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        EuclideanSpace.proj (⟨i.1, lt_of_lt_of_le i.2 hd₀⟩ : Fin d₀))
  let lift2 : InputSpace 2 → InputSpace d₀ := fun v ↦
    WithLp.toLp 2 fun j : Fin d₀ ↦
      if j.1 = 0 then v 0 else if j.1 = 1 then v 1 else 0
  have hproj_apply : ∀ (x : InputSpace d₀) (i : Fin 2),
      proj2 x i = x ⟨i.1, lt_of_lt_of_le i.2 hd₀⟩ := fun x i ↦ rfl
  have hproj_lift : ∀ v : InputSpace 2, proj2 (lift2 v) = v := fun v ↦ by
    ext i; fin_cases i <;> simp [hproj_apply, lift2]
  have hinner_lift : ∀ (a : InputSpace 2) (x : InputSpace d₀),
      ⟪lift2 a, x⟫_ℝ = ⟪a, proj2 x⟫_ℝ := fun a x ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      hproj_apply]
    let i0 : Fin d₀ := ⟨0, by omega⟩
    let i1 : Fin d₀ := ⟨1, hd₀⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, x.ofLp j * (lift2 a).ofLp j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj1 : j.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hj0 : j.1 ≠ 0 := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
        simp [lift2, hj0, hj1]
    rw [hrest, add_zero]
    simp [lift2, i0, i1]
  let m : Fin 3 → InputSpace d₀ := fun i ↦ lift2 (ceNormals i)
  have hm_ne : ∀ i : Fin 3, m i ≠ 0 := fun i h ↦
    ceNormals_ne_zero i (by simpa [m, hproj_lift] using congrArg proj2 h)
  let S : Fin 3 → HyperplaneArrangement.AffineHyperplane ℝ (InputSpace d₀) :=
    fun i ↦ affineHyperplaneOfBreakline (hm_ne i) 0
  have hS_inj : Function.Injective S := fun i j hij ↦
    counterexampleBreaklines_injective (SetLike.ext fun v ↦ by
      have hmem := SetLike.ext_iff.mp hij (lift2 v)
      simpa [S, counterexampleBreaklines, m, hinner_lift, hproj_lift] using hmem)
  refine ⟨3, S, fun x ↦ counterexampleFunc (proj2 x),
    ⟨hS_inj, continuous_counterexampleFunc.comp proj2.continuous, ?_⟩, ?_⟩
  · intro C hC
    have hS_eq : ∀ k : Fin 3, (S k : Set (InputSpace d₀)) = breaklineHyperplane (m k, 0) :=
      fun k ↦ coe_affineHyperplaneOfBreakline (hm_ne k) 0
    obtain ⟨σ, _, rfl⟩ := exists_signCell_of_isBreaklineCell hS_eq hC
    by_cases hne : (signCell m (fun _ ↦ 0) σ).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hcell2 : IsBreaklineCell counterexampleBreaklines (signCell ceNormals (fun _ ↦ 0) σ) :=
        isBreaklineCell_of_signCell_nonempty
          (fun k ↦ coe_affineHyperplaneOfBreakline (ceNormals_ne_zero k) 0)
          ⟨proj2 x₀, fun k ↦ by simpa [m, hinner_lift] using hx₀ k⟩
      obtain ⟨a, b, hab⟩ := isPiecewiseAffineWithBreaklines_counterexample.2.2 _ hcell2
      refine ⟨lift2 a, b, fun x hx ↦ ?_⟩
      rw [hinner_lift]
      exact hab (proj2 x) (fun k ↦ by simpa [m, hinner_lift] using hx k)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨0, 0, fun _ hx ↦ False.elim hx⟩
  · rw [isRepresentable_iff]
    rintro ⟨d₁, W, hW⟩
    apply not_isRepresentable_counterexampleFunc
    rw [isRepresentable_iff]
    refine ⟨d₁, (fun j ↦ proj2 (W.1 j), W.2.1, W.2.2.1, W.2.2.2), funext fun v ↦ ?_⟩
    have hval := congrFun hW (lift2 v)
    simp only [hproj_lift] at hval
    rw [← hval, response_apply, response_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : ⟪proj2 (W.1 j), v⟫_ℝ = ⟪W.1 j, lift2 v⟫_ℝ :=
      (real_inner_comm _ _).trans ((hinner_lift v (W.1 j)).symm.trans (real_inner_comm _ _))
    rw [hinner]

end Papers.arxiv_2108_05643
