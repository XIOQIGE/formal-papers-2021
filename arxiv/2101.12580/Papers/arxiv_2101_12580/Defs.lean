module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Connor Paul Wilson,
"On the Baire class of n-Dimensional Boundary Functions", arXiv:2101.12580 (v1),
https://arxiv.org/abs/2101.12580. Original paper copyright (c) 2021 Connor Paul Wilson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Topology.Path.Arc
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# Core Definitions for Planar Boundary Functions

Definitions and basic API for `arXiv:2101.12580v1`: upper half-plane frontier
(`frontier_upperHalfPlaneSet`, `ofReal_mem_frontier_upperHalfPlaneSet`), strips, lines,
curvilinear arcs, boundary functions, vertical segments, strip meeting, and bilateral accumulation.
-/

public section

namespace Papers.arxiv_2101_12580

open Filter Function Metric Set Topology
open scoped unitInterval

/-! ### 1. Upper half-plane, frontier, strips, and horizontal lines -/

/-- The closure of `UpperHalfPlane.upperHalfPlaneSet` is `{z : ℂ | 0 ≤ z.im}`. -/
theorem closure_upperHalfPlaneSet :
    closure UpperHalfPlane.upperHalfPlaneSet = {z : ℂ | 0 ≤ z.im} := by
  refine Subset.antisymm
    (closure_minimal (fun z (hz : 0 < z.im) ↦ le_of_lt hz)
      (isClosed_le continuous_const Complex.continuous_im))
    fun z (hz : 0 ≤ z.im) ↦ Metric.mem_closure_iff.mpr fun ε hε ↦
      ⟨z + ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · change 0 < (z + ((ε / 2 : ℝ) : ℂ) * Complex.I).im
    simp; linarith
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith

private lemma interior_upperHalfPlaneSet :
    interior UpperHalfPlane.upperHalfPlaneSet = UpperHalfPlane.upperHalfPlaneSet :=
  UpperHalfPlane.isOpen_upperHalfPlaneSet.interior_eq

/-- The frontier of `UpperHalfPlane.upperHalfPlaneSet` in `ℂ` is `{z : ℂ | z.im = 0}`. -/
theorem frontier_upperHalfPlaneSet :
    frontier UpperHalfPlane.upperHalfPlaneSet = {z : ℂ | z.im = 0} := by
  rw [frontier, closure_upperHalfPlaneSet, interior_upperHalfPlaneSet]
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Every real number coerced to `ℂ` lies on `frontier UpperHalfPlane.upperHalfPlaneSet`. -/
theorem ofReal_mem_frontier_upperHalfPlaneSet (x : ℝ) :
    (x : ℂ) ∈ frontier UpperHalfPlane.upperHalfPlaneSet := by
  simp [frontier_upperHalfPlaneSet]

/-- Canonical homeomorphism `ℝ ≃ₜ ↥(frontier UpperHalfPlane.upperHalfPlaneSet)`. -/
def realHomeomorphFrontierUpperHalfPlane :
    ℝ ≃ₜ ↥(frontier UpperHalfPlane.upperHalfPlaneSet) where
  toFun x := ⟨(x : ℂ), ofReal_mem_frontier_upperHalfPlaneSet x⟩
  invFun z := z.1.re
  left_inv x := Complex.ofReal_re x
  right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| Complex.ext (Complex.ofReal_re z.re)
    ((Complex.ofReal_im z.re).trans
      (show z.im = 0 by simpa [frontier_upperHalfPlaneSet] using hz).symm)
  continuous_toFun :=
    Complex.continuous_ofReal.subtype_mk ofReal_mem_frontier_upperHalfPlaneSet
  continuous_invFun := Complex.continuous_re.comp continuous_subtype_val

theorem realHomeomorphFrontierUpperHalfPlane_def (x : ℝ) :
    ((realHomeomorphFrontierUpperHalfPlane x :
      ↥(frontier UpperHalfPlane.upperHalfPlaneSet)) : ℂ) = (x : ℂ) := by rfl
@[simp, grind =]
theorem realHomeomorphFrontierUpperHalfPlane_apply (x : ℝ) :
    realHomeomorphFrontierUpperHalfPlane x =
      ⟨(x : ℂ), ofReal_mem_frontier_upperHalfPlaneSet x⟩ := by rfl
theorem coe_realHomeomorphFrontierUpperHalfPlane_apply (x : ℝ) :
    ((realHomeomorphFrontierUpperHalfPlane x :
      ↥(frontier UpperHalfPlane.upperHalfPlaneSet)) : ℂ) = (x : ℂ) := by rfl
@[simp, grind =]
theorem realHomeomorphFrontierUpperHalfPlane_symm_apply
    (z : ↥(frontier UpperHalfPlane.upperHalfPlaneSet)) :
    realHomeomorphFrontierUpperHalfPlane.symm z = z.1.re := by rfl

/-- The open horizontal strip `H_n = {z : ℂ | 0 < z.im ∧ z.im < (n : ℝ)⁻¹}`. -/
def upperHalfPlaneStrip (n : ℕ) : Set ℂ := {z : ℂ | 0 < z.im ∧ z.im < (n : ℝ)⁻¹}
theorem upperHalfPlaneStrip_def (n : ℕ) :
    upperHalfPlaneStrip n = {z : ℂ | 0 < z.im ∧ z.im < (n : ℝ)⁻¹} := by rfl
@[simp, grind =]
theorem mem_upperHalfPlaneStrip_iff {n : ℕ} {z : ℂ} :
    z ∈ upperHalfPlaneStrip n ↔ 0 < z.im ∧ z.im < (n : ℝ)⁻¹ := by rfl
theorem isOpen_upperHalfPlaneStrip (n : ℕ) : IsOpen (upperHalfPlaneStrip n) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
theorem upperHalfPlaneStrip_subset_upperHalfPlaneSet (n : ℕ) :
    upperHalfPlaneStrip n ⊆ UpperHalfPlane.upperHalfPlaneSet := fun _ hz ↦ hz.1
theorem upperHalfPlaneStrip_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    upperHalfPlaneStrip n ⊆ upperHalfPlaneStrip m := fun _ hz ↦
  ⟨hz.1, hz.2.trans_le (inv_anti₀ (by positivity : (0 : ℝ) < m) (Nat.cast_le.mpr hmn))⟩

/-- The horizontal line `X_n = {z : ℂ | z.im = (n : ℝ)⁻¹}` at height `1 / n`. -/
def upperHalfPlaneLine (n : ℕ) : Set ℂ := {z : ℂ | z.im = (n : ℝ)⁻¹}
theorem upperHalfPlaneLine_def (n : ℕ) :
    upperHalfPlaneLine n = {z : ℂ | z.im = (n : ℝ)⁻¹} := by rfl
@[simp, grind =]
theorem mem_upperHalfPlaneLine_iff {n : ℕ} {z : ℂ} :
    z ∈ upperHalfPlaneLine n ↔ z.im = (n : ℝ)⁻¹ := by rfl
theorem isClosed_upperHalfPlaneLine (n : ℕ) : IsClosed (upperHalfPlaneLine n) :=
  isClosed_eq Complex.continuous_im continuous_const
theorem upperHalfPlaneLine_subset_upperHalfPlaneSet {n : ℕ} (hn : 1 ≤ n) :
    upperHalfPlaneLine n ⊆ UpperHalfPlane.upperHalfPlaneSet := fun _ hz ↦
  (inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by omega) : (0 : ℝ) < n)).trans_eq
    (mem_upperHalfPlaneLine_iff.mp hz).symm

/-! ### 2. Simple arcs at boundary points, boundary functions, and vertical segments -/

/-- A subset `γ ⊆ ℂ` is a simple arc in the upper half-plane at `x` when
`x ∈ frontier UpperHalfPlane.upperHalfPlaneSet` and `γ` is the range of an injective path from
`x` with `γ \ {x} ⊆ UpperHalfPlane.upperHalfPlaneSet`. -/
def IsUpperHalfPlaneArcAt (x : ℂ) (γ : Set ℂ) : Prop :=
  x ∈ frontier UpperHalfPlane.upperHalfPlaneSet ∧
    ∃ (y : ℂ) (α : Path x y), Function.Injective α ∧ Set.range α = γ ∧
      γ \ {x} ⊆ UpperHalfPlane.upperHalfPlaneSet
theorem isUpperHalfPlaneArcAt_def (x : ℂ) (γ : Set ℂ) :
    IsUpperHalfPlaneArcAt x γ =
      (x ∈ frontier UpperHalfPlane.upperHalfPlaneSet ∧
        ∃ (y : ℂ) (α : Path x y), Function.Injective α ∧ Set.range α = γ ∧
          γ \ {x} ⊆ UpperHalfPlane.upperHalfPlaneSet) := by rfl
@[simp, grind =]
theorem isUpperHalfPlaneArcAt_iff {x : ℂ} {γ : Set ℂ} :
    IsUpperHalfPlaneArcAt x γ ↔
      x ∈ frontier UpperHalfPlane.upperHalfPlaneSet ∧
        ∃ (y : ℂ) (α : Path x y), Function.Injective α ∧ Set.range α = γ ∧
          γ \ {x} ⊆ UpperHalfPlane.upperHalfPlaneSet := by rfl

section ArcBasic
variable {x : ℂ} {γ : Set ℂ}

theorem IsUpperHalfPlaneArcAt.mem_frontier (h : IsUpperHalfPlaneArcAt x γ) :
    x ∈ frontier UpperHalfPlane.upperHalfPlaneSet := h.1
theorem IsUpperHalfPlaneArcAt.im_eq_zero (h : IsUpperHalfPlaneArcAt x γ) : x.im = 0 := by
  simpa [frontier_upperHalfPlaneSet] using h.mem_frontier
theorem IsUpperHalfPlaneArcAt.self_mem (h : IsUpperHalfPlaneArcAt x γ) : x ∈ γ :=
  let ⟨_, α, _, hrange, _⟩ := h.2; hrange ▸ α.source_mem_range
theorem IsUpperHalfPlaneArcAt.sdiff_subset_upperHalfPlaneSet (h : IsUpperHalfPlaneArcAt x γ) :
    γ \ {x} ⊆ UpperHalfPlane.upperHalfPlaneSet := h.2.choose_spec.choose_spec.2.2
theorem IsUpperHalfPlaneArcAt.im_nonneg (h : IsUpperHalfPlaneArcAt x γ) {z : ℂ} (hz : z ∈ γ) :
    0 ≤ z.im :=
  (eq_or_ne z x).elim (fun hzx ↦ hzx ▸ h.im_eq_zero.ge)
    (fun hzx ↦ le_of_lt (h.sdiff_subset_upperHalfPlaneSet ⟨hz, hzx⟩))
theorem IsUpperHalfPlaneArcAt.inter_frontier_eq_singleton (h : IsUpperHalfPlaneArcAt x γ) :
    γ ∩ frontier UpperHalfPlane.upperHalfPlaneSet = {x} :=
  Subset.antisymm (fun _ ⟨hzγ, hzf⟩ ↦ mem_singleton_iff.mpr (by_contra fun hzx ↦
    (h.sdiff_subset_upperHalfPlaneSet ⟨hzγ, hzx⟩).ne'
      (by simpa [frontier_upperHalfPlaneSet] using hzf)))
    (singleton_subset_iff.mpr ⟨h.self_mem, h.mem_frontier⟩)
theorem IsUpperHalfPlaneArcAt.isCompact (h : IsUpperHalfPlaneArcAt x γ) : IsCompact γ :=
  let ⟨_, α, _, hrange, _⟩ := h.2; hrange ▸ isCompact_range α.continuous
theorem IsUpperHalfPlaneArcAt.isClosed (h : IsUpperHalfPlaneArcAt x γ) : IsClosed γ :=
  h.isCompact.isClosed

end ArcBasic

/-- A map `φ : ↥E → Y` is a boundary function for `f` on `E ⊆ ℂ` when at every `x ∈ E` there is
an upper-half-plane arc `γ` at `x` along which `f` converges to `φ x`. -/
def IsBoundaryFunction {Y : Type*} [TopologicalSpace Y]
    (f : ↥UpperHalfPlane.upperHalfPlaneSet → Y) (E : Set ℂ) (φ : ↥E → Y) : Prop :=
  ∀ x : ↥E, ∃ γ : Set ℂ, IsUpperHalfPlaneArcAt (x : ℂ) γ ∧
    Filter.Tendsto f (Filter.comap Subtype.val (𝓝[γ \ {(x : ℂ)}] (x : ℂ))) (𝓝 (φ x))
theorem isBoundaryFunction_def {Y : Type*} [TopologicalSpace Y]
    (f : ↥UpperHalfPlane.upperHalfPlaneSet → Y) (E : Set ℂ) (φ : ↥E → Y) :
    IsBoundaryFunction f E φ = (∀ x : ↥E, ∃ γ : Set ℂ, IsUpperHalfPlaneArcAt (x : ℂ) γ ∧
      Filter.Tendsto f (Filter.comap Subtype.val (𝓝[γ \ {(x : ℂ)}] (x : ℂ))) (𝓝 (φ x))) := by
  rfl
@[simp, grind =]
theorem isBoundaryFunction_iff {Y : Type*} [TopologicalSpace Y]
    {f : ↥UpperHalfPlane.upperHalfPlaneSet → Y} {E : Set ℂ} {φ : ↥E → Y} :
    IsBoundaryFunction f E φ ↔ ∀ x : ↥E, ∃ γ : Set ℂ, IsUpperHalfPlaneArcAt (x : ℂ) γ ∧
      Filter.Tendsto f (Filter.comap Subtype.val (𝓝[γ \ {(x : ℂ)}] (x : ℂ))) (𝓝 (φ x)) := by
  rfl
theorem IsBoundaryFunction.subset_frontier {Y : Type*} [TopologicalSpace Y]
    {f : ↥UpperHalfPlane.upperHalfPlaneSet → Y} {E : Set ℂ} {φ : ↥E → Y}
    (h : IsBoundaryFunction f E φ) : E ⊆ frontier UpperHalfPlane.upperHalfPlaneSet :=
  fun x hx ↦ (h ⟨x, hx⟩).choose_spec.1.mem_frontier

/-- The vertical line segment `{(x : ℂ) + (t : ℂ) * Complex.I | t ∈ [0, r]}` based at `x`. -/
def verticalSegment (x r : ℝ) : Set ℂ :=
  (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) '' Icc 0 r
theorem verticalSegment_def (x r : ℝ) :
    verticalSegment x r = (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) '' Icc 0 r := by rfl
@[simp, grind =]
theorem mem_verticalSegment_iff {x r : ℝ} {z : ℂ} :
    z ∈ verticalSegment x r ↔ ∃ t ∈ Icc 0 r, (x : ℂ) + (t : ℂ) * Complex.I = z := by rfl

/-! ### 3. Strip meeting and bilateral accumulation -/

/-- Two arcs `γ₁` (at `x₁`) and `γ₂` (at `x₂`) meet in `closure (upperHalfPlaneStrip n)` when
they admit intersecting subarcs at `x₁` and `x₂` inside `closure (upperHalfPlaneStrip n)`. -/
def ArcsMeetInStrip (γ₁ : Set ℂ) (x₁ : ℂ) (γ₂ : Set ℂ) (x₂ : ℂ) (n : ℕ) : Prop :=
  ∃ γ₁' γ₂' : Set ℂ,
    IsUpperHalfPlaneArcAt x₁ γ₁' ∧ γ₁' ⊆ γ₁ ∧ γ₁' ⊆ closure (upperHalfPlaneStrip n) ∧
    IsUpperHalfPlaneArcAt x₂ γ₂' ∧ γ₂' ⊆ γ₂ ∧ γ₂' ⊆ closure (upperHalfPlaneStrip n) ∧
    (γ₁' ∩ γ₂').Nonempty
theorem arcsMeetInStrip_def (γ₁ : Set ℂ) (x₁ : ℂ) (γ₂ : Set ℂ) (x₂ : ℂ) (n : ℕ) :
    ArcsMeetInStrip γ₁ x₁ γ₂ x₂ n =
      (∃ γ₁' γ₂' : Set ℂ,
        IsUpperHalfPlaneArcAt x₁ γ₁' ∧ γ₁' ⊆ γ₁ ∧ γ₁' ⊆ closure (upperHalfPlaneStrip n) ∧
        IsUpperHalfPlaneArcAt x₂ γ₂' ∧ γ₂' ⊆ γ₂ ∧ γ₂' ⊆ closure (upperHalfPlaneStrip n) ∧
        (γ₁' ∩ γ₂').Nonempty) := by rfl
@[simp, grind =]
theorem arcsMeetInStrip_iff {γ₁ : Set ℂ} {x₁ : ℂ} {γ₂ : Set ℂ} {x₂ : ℂ} {n : ℕ} :
    ArcsMeetInStrip γ₁ x₁ γ₂ x₂ n ↔
      ∃ γ₁' γ₂' : Set ℂ,
        IsUpperHalfPlaneArcAt x₁ γ₁' ∧ γ₁' ⊆ γ₁ ∧ γ₁' ⊆ closure (upperHalfPlaneStrip n) ∧
        IsUpperHalfPlaneArcAt x₂ γ₂' ∧ γ₂' ⊆ γ₂ ∧ γ₂' ⊆ closure (upperHalfPlaneStrip n) ∧
        (γ₁' ∩ γ₂').Nonempty := by rfl
theorem ArcsMeetInStrip.symm {γ₁ γ₂ : Set ℂ} {x₁ x₂ : ℂ} {n : ℕ}
    (h : ArcsMeetInStrip γ₁ x₁ γ₂ x₂ n) : ArcsMeetInStrip γ₂ x₂ γ₁ x₁ n :=
  let ⟨γ₁', γ₂', h₁, hs₁, hc₁, h₂, hs₂, hc₂, hne⟩ := h
  ⟨γ₂', γ₁', h₂, hs₂, hc₂, h₁, hs₁, hc₁, inter_comm γ₁' γ₂' ▸ hne⟩
theorem not_arcsMeetInStrip_of_disjoint {γ₁ γ₂ : Set ℂ} {x₁ x₂ : ℂ} {n : ℕ}
    (hdj : Disjoint γ₁ γ₂) : ¬ ArcsMeetInStrip γ₁ x₁ γ₂ x₂ n :=
  fun ⟨_, _, _, hs₁, _, _, hs₂, _, _, hz₁, hz₂⟩ ↦ hdj.le_bot ⟨hs₁ hz₁, hs₂ hz₂⟩

/-- Bilateral accumulation points of `S ⊆ ℝ`. -/
def bilateralAcc (S : Set ℝ) : Set ℝ :=
  {z : ℝ | (∀ δ > 0, (Ioo (z - δ) z ∩ S).Nonempty) ∧ (∀ δ > 0, (Ioo z (z + δ) ∩ S).Nonempty)}
theorem bilateralAcc_def (S : Set ℝ) :
    bilateralAcc S = {z : ℝ | (∀ δ > 0, (Ioo (z - δ) z ∩ S).Nonempty) ∧
      (∀ δ > 0, (Ioo z (z + δ) ∩ S).Nonempty)} := by rfl
@[simp, grind =]
theorem mem_bilateralAcc_iff {S : Set ℝ} {z : ℝ} :
    z ∈ bilateralAcc S ↔ (∀ δ > 0, (Ioo (z - δ) z ∩ S).Nonempty) ∧
      (∀ δ > 0, (Ioo z (z + δ) ∩ S).Nonempty) := by rfl

end Papers.arxiv_2101_12580

end
