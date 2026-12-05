module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radoslaw Pytlak, Damian Suski, "Numerical
   procedure for optimal control of hybrid systems with sliding modes, Part I",
   arXiv:2101.05829, https://arxiv.org/abs/2101.05829. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Filippov
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Systems with Sliding Modes and Optimal Control Problem `(P)`

Formalization of the hybrid sliding-mode dynamics, Filippov vector-field construction, exit
conditions, index-2 differential-algebraic reformulation, piecewise-constant control space `𝒰`,
and optimal control problem `(P)` from Pytlak and Suski (`arXiv:2101.05829`), grounded in the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Switching surface & mode regions**: `switchingSurface`, `modeOneRegion`, and
   `modeTwoRegion`, partitioning the state space into `{g < 0}`, `Σ = {g = 0}`, and `{0 < g}`.
2. **Transversal crossing vs. sliding mode entrance**: `IsTransversalCrossing12`,
   `IsTransversalCrossing21`, `IsAttractingSliding`, and `IsEscapingSliding`, together with exact
   equivalences to `ODE.IsFilippovCrossing`, `ODE.IsFilippovAttracting`, `ODE.IsFilippovEscaping`,
   and `ODE.IsFilippovSliding` from `PaperLib.Analysis.ODE.Filippov`.
3. **Filippov convex-combination coefficient & sliding vector field**: `filippovAlpha` and
   `filippovVectorField`, proving `filippovAlpha = 1 - ODE.filippovWeight`,
   `filippovVectorField = ODE.filippovSlidingVec`, tangency `gx (filippovVectorField gx v₁ v₂) = 0`,
   uniqueness of `α`, strict interior bounds `α ∈ (0, 1)` under attracting sliding, and
   normal-scaling invariance.
4. **Sliding mode exit conditions**: characterization of the mode-1 exit boundary `α = 0`
   (`gx v₁ = 0`) and mode-2 exit boundary `α - 1 = 0` (`gx v₂ = 0`), plus strict sign transitions
   `α < 0` and `1 < α` under `gx v₂ < gx v₁`.
5. **Index-2 sliding DAE reformulation**: `IsSlidingDAESolution` on `EuclideanSpace ℝ (Fin n)`
   modeling `x' = f_F(x, u) + g_x(x)^T z` and `0 = g(x)`, proving that under `g_x(x(t)) ≠ 0` and
   `g_x(x(t)) f¹ ≠ g_x(x(t)) f²` on an open interval, differentiating `g(x(t)) = 0` forces
   `z(t) = 0` and `x'(t) = f_F(x(t), u(t))`.
6. **Piecewise-constant admissible controls & problem `(P)`**: `controlGrid`, `controlSubinterval`,
   `evalPiecewiseControl`, `IsAdmissibleDiscreteControl`, convexity of the admissible control set,
   left/right grid limits, reduced objective/constraint functionals `reducedObjective`,
   `reducedEqConstraint`, `reducedIneqConstraint`, `IsFeasibleControl`, `IsOptimalControl`, and
   a concrete two-dimensional sliding-mode witness.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2101_05829

/-! ### 1. Switching Surface and Mode Regions -/

section ModeRegions

variable {E : Type*}

/-- The switching surface `Σ = {x | g x = 0}` separating the two hybrid modes. -/
def switchingSurface (g : E → ℝ) : Set E :=
  {x | g x = 0}

theorem switchingSurface_def (g : E → ℝ) : switchingSurface g = {x | g x = 0} := rfl

@[simp]
theorem mem_switchingSurface_iff {g : E → ℝ} {x : E} : x ∈ switchingSurface g ↔ g x = 0 := Iff.rfl

/-- The mode-1 region `{x | g x < 0}` where the system evolves via `x' = f¹(x, u)`. -/
def modeOneRegion (g : E → ℝ) : Set E :=
  {x | g x < 0}

theorem modeOneRegion_def (g : E → ℝ) : modeOneRegion g = {x | g x < 0} := rfl

@[simp]
theorem mem_modeOneRegion_iff {g : E → ℝ} {x : E} : x ∈ modeOneRegion g ↔ g x < 0 := Iff.rfl

/-- The mode-2 region `{x | 0 < g x}` where the system evolves via `x' = f²(x, u)`. -/
def modeTwoRegion (g : E → ℝ) : Set E :=
  {x | 0 < g x}

theorem modeTwoRegion_def (g : E → ℝ) : modeTwoRegion g = {x | 0 < g x} := rfl

@[simp]
theorem mem_modeTwoRegion_iff {g : E → ℝ} {x : E} : x ∈ modeTwoRegion g ↔ 0 < g x := Iff.rfl

/-- The switching surface is disjoint from the mode-1 region. -/
theorem disjoint_switchingSurface_modeOneRegion (g : E → ℝ) :
    Disjoint (switchingSurface g) (modeOneRegion g) :=
  Set.disjoint_left.mpr fun _ hx0 hx1 ↦ ne_of_lt hx1 hx0

/-- The switching surface is disjoint from the mode-2 region. -/
theorem disjoint_switchingSurface_modeTwoRegion (g : E → ℝ) :
    Disjoint (switchingSurface g) (modeTwoRegion g) :=
  Set.disjoint_left.mpr fun _ hx0 hx2 ↦ ne_of_gt hx2 hx0

/-- The mode-1 and mode-2 regions are disjoint. -/
theorem disjoint_modeOneRegion_modeTwoRegion (g : E → ℝ) :
    Disjoint (modeOneRegion g) (modeTwoRegion g) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦
    lt_asymm (mem_modeOneRegion_iff.mp hx1) (mem_modeTwoRegion_iff.mp hx2)

/-- Every state lies in `modeOneRegion g`, `switchingSurface g`, or `modeTwoRegion g`. -/
theorem univ_eq_modeOne_union_switching_union_modeTwo (g : E → ℝ) :
    (Set.univ : Set E) = modeOneRegion g ∪ switchingSurface g ∪ modeTwoRegion g := by
  ext x
  simp only [mem_univ, mem_union, mem_modeOneRegion_iff, mem_switchingSurface_iff,
    mem_modeTwoRegion_iff, true_iff]
  rcases lt_trichotomy (g x) 0 with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

end ModeRegions

/-! ### 2. Transversal Crossing and Sliding Mode Entrance -/

section RegimeClassification

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Transversal crossing from mode 1 (`g < 0`) to mode 2 (`g > 0`): `0 < gx v₁` and
`0 < gx v₂`. -/
def IsTransversalCrossing12 (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : Prop :=
  0 < gx v₁ ∧ 0 < gx v₂

theorem isTransversalCrossing12_def (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    IsTransversalCrossing12 gx v₁ v₂ = (0 < gx v₁ ∧ 0 < gx v₂) := rfl

@[simp]
theorem isTransversalCrossing12_iff {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsTransversalCrossing12 gx v₁ v₂ ↔ 0 < gx v₁ ∧ 0 < gx v₂ := Iff.rfl

/-- Transversal crossing from mode 2 (`g > 0`) to mode 1 (`g < 0`): `gx v₁ < 0` and
`gx v₂ < 0`. -/
def IsTransversalCrossing21 (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : Prop :=
  gx v₁ < 0 ∧ gx v₂ < 0

theorem isTransversalCrossing21_def (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    IsTransversalCrossing21 gx v₁ v₂ = (gx v₁ < 0 ∧ gx v₂ < 0) := rfl

@[simp]
theorem isTransversalCrossing21_iff {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsTransversalCrossing21 gx v₁ v₂ ↔ gx v₁ < 0 ∧ gx v₂ < 0 := Iff.rfl

/-- Attracting sliding entrance when `v₁` is the mode-1 field (`g < 0`) and `v₂` is the mode-2
field (`g > 0`): `0 < gx v₁` and `gx v₂ < 0`, so both fields point toward `Σ`. -/
def IsAttractingSliding (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : Prop :=
  0 < gx v₁ ∧ gx v₂ < 0

theorem isAttractingSliding_def (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    IsAttractingSliding gx v₁ v₂ = (0 < gx v₁ ∧ gx v₂ < 0) := rfl

@[simp]
theorem isAttractingSliding_iff {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsAttractingSliding gx v₁ v₂ ↔ 0 < gx v₁ ∧ gx v₂ < 0 := Iff.rfl

/-- Escaping sliding when `v₁` is on `{g < 0}` and `v₂` is on `{g > 0}`: `gx v₁ < 0` and
`0 < gx v₂`. -/
def IsEscapingSliding (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : Prop :=
  gx v₁ < 0 ∧ 0 < gx v₂

theorem isEscapingSliding_def (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    IsEscapingSliding gx v₁ v₂ = (gx v₁ < 0 ∧ 0 < gx v₂) := rfl

@[simp]
theorem isEscapingSliding_iff {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsEscapingSliding gx v₁ v₂ ↔ gx v₁ < 0 ∧ 0 < gx v₂ := Iff.rfl

/-- Equivalence between `IsAttractingSliding` (with `v₁` on `{g < 0}` and `v₂` on `{g > 0}`) and
`ODE.IsFilippovAttracting gx v₂ v₁` (where the first vector argument lies on `{g > 0}`). -/
theorem isAttractingSliding_iff_isFilippovAttracting {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsAttractingSliding gx v₁ v₂ ↔ ODE.IsFilippovAttracting gx v₂ v₁ := by
  simp only [isAttractingSliding_iff, ODE.isFilippovAttracting_iff, and_comm]

/-- Equivalence between `IsAttractingSliding gx v₁ v₂` and `ODE.IsFilippovEscaping gx v₁ v₂`. -/
theorem isAttractingSliding_iff_isFilippovEscaping {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    IsAttractingSliding gx v₁ v₂ ↔ ODE.IsFilippovEscaping gx v₁ v₂ := Iff.rfl

/-- Attracting sliding implies `ODE.IsFilippovSliding gx v₁ v₂`. -/
theorem IsAttractingSliding.isFilippovSliding {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsAttractingSliding gx v₁ v₂) : ODE.IsFilippovSliding gx v₁ v₂ :=
  mul_neg_of_pos_of_neg h.1 h.2

/-- Exact equivalence between `ODE.IsFilippovSliding` and attracting or escaping sliding. -/
theorem isFilippovSliding_iff_attracting_or_escaping {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    ODE.IsFilippovSliding gx v₁ v₂ ↔
      IsAttractingSliding gx v₁ v₂ ∨ IsEscapingSliding gx v₁ v₂ := by
  rw [ODE.isFilippovSliding_iff_attracting_or_escaping, or_comm]
  rfl

/-- Exact equivalence between `ODE.IsFilippovCrossing` and transversal crossing in either
direction. -/
theorem isFilippovCrossing_iff_transversal {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    ODE.IsFilippovCrossing gx v₁ v₂ ↔
      IsTransversalCrossing12 gx v₁ v₂ ∨ IsTransversalCrossing21 gx v₁ v₂ :=
  ODE.isFilippovCrossing_iff_same_sign

/-- Transversal crossing from mode 1 to mode 2 implies `ODE.IsFilippovCrossing`. -/
theorem IsTransversalCrossing12.isFilippovCrossing {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsTransversalCrossing12 gx v₁ v₂) : ODE.IsFilippovCrossing gx v₁ v₂ :=
  mul_pos h.1 h.2

/-- Transversal crossing from mode 1 to mode 2 and attracting sliding are mutually exclusive. -/
theorem IsTransversalCrossing12.not_isAttractingSliding {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsTransversalCrossing12 gx v₁ v₂) : ¬ IsAttractingSliding gx v₁ v₂ :=
  fun ha ↦ lt_asymm h.2 ha.2

/-- Attracting sliding and transversal crossing from mode 1 to mode 2 are mutually exclusive. -/
theorem IsAttractingSliding.not_isTransversalCrossing12 {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsAttractingSliding gx v₁ v₂) : ¬ IsTransversalCrossing12 gx v₁ v₂ :=
  fun hc ↦ h.isFilippovSliding.not_crossing hc.isFilippovCrossing

/-- In the attracting sliding regime, `gx v₂ < gx v₁` and `gx v₁ ≠ gx v₂`. -/
theorem IsAttractingSliding.map_gt {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsAttractingSliding gx v₁ v₂) : gx v₂ < gx v₁ :=
  lt_trans h.2 h.1

theorem IsAttractingSliding.map_ne {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsAttractingSliding gx v₁ v₂) : gx v₁ ≠ gx v₂ :=
  ne_of_gt h.map_gt

/-- On `switchingSurface g`, the attracting sliding locus coincides with
`ODE.filippovAttractingRegion` (with swapped fields) and lies inside `ODE.filippovSlidingRegion`. -/
theorem attractingSlidingSet_eq_filippovAttractingRegion {g : E → ℝ} {gx : E → E →ₗ[ℝ] ℝ}
    {f₁ f₂ : E → E} :
    {x ∈ switchingSurface g | IsAttractingSliding (gx x) (f₁ x) (f₂ x)} =
      ODE.filippovAttractingRegion (switchingSurface g) gx f₂ f₁ := by
  ext x
  simp only [mem_ofPred_eq, ODE.mem_filippovAttractingRegion_iff,
    isAttractingSliding_iff_isFilippovAttracting]

theorem attractingSlidingSet_subset_filippovSlidingRegion {g : E → ℝ} {gx : E → E →ₗ[ℝ] ℝ}
    {f₁ f₂ : E → E} :
    {x ∈ switchingSurface g | IsAttractingSliding (gx x) (f₁ x) (f₂ x)} ⊆
      ODE.filippovSlidingRegion (switchingSurface g) gx f₁ f₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.isFilippovSliding⟩

end RegimeClassification

/-! ### 3. Filippov Convex-Combination Coefficient and Sliding Vector Field -/

section FilippovField

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The Filippov convex-combination coefficient
`α(x, u) = gx(x) f¹(x, u) / gx(x)(f¹(x, u) - f²(x, u))`. -/
noncomputable def filippovAlpha (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : ℝ :=
  gx v₁ / gx (v₁ - v₂)

theorem filippovAlpha_def (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    filippovAlpha gx v₁ v₂ = gx v₁ / gx (v₁ - v₂) := rfl

/-- The Filippov sliding vector field `f_F(x, u) = (1 - α) f¹(x, u) + α f²(x, u)`. -/
noncomputable def filippovVectorField (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : E :=
  (1 - filippovAlpha gx v₁ v₂) • v₁ + filippovAlpha gx v₁ v₂ • v₂

theorem filippovVectorField_def (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    filippovVectorField gx v₁ v₂ =
      (1 - filippovAlpha gx v₁ v₂) • v₁ + filippovAlpha gx v₁ v₂ • v₂ := rfl

/-- Exact relation to `ODE.filippovWeight`: when `gx v₁ ≠ gx v₂`,
`filippovAlpha gx v₁ v₂ = 1 - ODE.filippovWeight gx v₁ v₂`. -/
theorem filippovAlpha_eq_one_sub_filippovWeight {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : gx v₁ ≠ gx v₂) :
    filippovAlpha gx v₁ v₂ = 1 - ODE.filippovWeight gx v₁ v₂ := by
  have hsub₁ : gx v₁ - gx v₂ ≠ 0 := sub_ne_zero.mpr h
  have hsub₂ : gx v₂ - gx v₁ ≠ 0 := sub_ne_zero.mpr h.symm
  rw [filippovAlpha_def, map_sub, ODE.filippovWeight_def]
  field_simp [hsub₁, hsub₂]
  ring

/-- Exact equality between `filippovVectorField` and `ODE.filippovSlidingVec` whenever
`gx v₁ ≠ gx v₂`. -/
theorem filippovVectorField_eq_filippovSlidingVec {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : gx v₁ ≠ gx v₂) :
    filippovVectorField gx v₁ v₂ = ODE.filippovSlidingVec gx v₁ v₂ := by
  rw [filippovVectorField_def, ODE.filippovSlidingVec_def,
    filippovAlpha_eq_one_sub_filippovWeight h, sub_sub_cancel]

/-- **Tangency**: whenever `gx v₁ ≠ gx v₂`, `gx (filippovVectorField gx v₁ v₂) = 0`. -/
theorem map_filippovVectorField_eq_zero {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : gx v₁ ≠ gx v₂) :
    gx (filippovVectorField gx v₁ v₂) = 0 := by
  rw [filippovVectorField_eq_filippovSlidingVec h]
  exact ODE.map_filippovSlidingVec_eq_zero h

/-- **Uniqueness of `filippovAlpha`**: whenever `gx v₁ ≠ gx v₂`, `a = filippovAlpha gx v₁ v₂` is
the unique real scalar satisfying `gx ((1 - a) • v₁ + a • v₂) = 0`. -/
theorem filippovAlpha_unique {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} {a : ℝ}
    (h : gx v₁ ≠ gx v₂) (htan : gx ((1 - a) • v₁ + a • v₂) = 0) :
    a = filippovAlpha gx v₁ v₂ ∧ (1 - a) • v₁ + a • v₂ = filippovVectorField gx v₁ v₂ := by
  have htan' : gx ((1 - a) • v₁ + (1 - (1 - a)) • v₂) = 0 := by
    rwa [sub_sub_cancel]
  obtain ⟨hlam, hvec⟩ := ODE.filippovSlidingVec_unique h htan'
  have ha : a = filippovAlpha gx v₁ v₂ := by
    rw [filippovAlpha_eq_one_sub_filippovWeight h]
    linarith
  refine ⟨ha, ?_⟩
  rw [sub_sub_cancel] at hvec
  exact hvec.trans (filippovVectorField_eq_filippovSlidingVec h).symm

/-- In the attracting sliding regime `IsAttractingSliding gx v₁ v₂`, the coefficient `filippovAlpha`
lies strictly in `(0, 1)`. -/
theorem filippovAlpha_mem_Ioo_of_attracting {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsAttractingSliding gx v₁ v₂) :
    0 < filippovAlpha gx v₁ v₂ ∧ filippovAlpha gx v₁ v₂ < 1 := by
  obtain ⟨hw0, hw1⟩ := ODE.filippovWeight_mem_Ioo_of_sliding h.isFilippovSliding
  rw [filippovAlpha_eq_one_sub_filippovWeight h.map_ne]
  exact ⟨sub_pos.mpr hw1, sub_lt_self _ hw0⟩

/-- In the attracting sliding regime, `filippovVectorField gx v₁ v₂` lies in the open segment
joining `v₁` and `v₂`. -/
theorem filippovVectorField_mem_openSegment_of_attracting {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (h : IsAttractingSliding gx v₁ v₂) :
    filippovVectorField gx v₁ v₂ ∈ openSegment ℝ v₁ v₂ := by
  rw [filippovVectorField_eq_filippovSlidingVec h.map_ne]
  exact ODE.filippovSlidingVec_mem_openSegment h.isFilippovSliding

/-- Scaling `gx` by any `c ≠ 0` leaves `filippovAlpha` and `filippovVectorField` invariant. -/
theorem filippovAlpha_smul_normal (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) {c : ℝ} (hc : c ≠ 0) :
    filippovAlpha (c • gx) v₁ v₂ = filippovAlpha gx v₁ v₂ := by
  simp only [filippovAlpha_def, LinearMap.smul_apply, smul_eq_mul]
  exact mul_div_mul_left (gx v₁) (gx (v₁ - v₂)) hc

theorem filippovVectorField_smul_normal (gx : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) {c : ℝ} (hc : c ≠ 0) :
    filippovVectorField (c • gx) v₁ v₂ = filippovVectorField gx v₁ v₂ := by
  simp only [filippovVectorField_def, filippovAlpha_smul_normal gx v₁ v₂ hc]

end FilippovField

/-! ### 4. Sliding Mode Exit Conditions -/

section ExitConditions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Mode-1 exit boundary characterization: whenever `gx v₁ ≠ gx v₂`, `filippovAlpha gx v₁ v₂ = 0`
if and only if `gx v₁ = 0`. -/
theorem filippovAlpha_eq_zero_iff {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (h : gx v₁ ≠ gx v₂) :
    filippovAlpha gx v₁ v₂ = 0 ↔ gx v₁ = 0 := by
  have hsub : gx (v₁ - v₂) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr h
  simp only [filippovAlpha_def, div_eq_zero_iff, hsub, or_false]

/-- Mode-2 exit boundary characterization: whenever `gx v₁ ≠ gx v₂`,
`filippovAlpha gx v₁ v₂ - 1 = 0` if and only if `gx v₂ = 0`. -/
theorem filippovAlpha_sub_one_eq_zero_iff {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (h : gx v₁ ≠ gx v₂) :
    filippovAlpha gx v₁ v₂ - 1 = 0 ↔ gx v₂ = 0 := by
  have hsub : gx (v₁ - v₂) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr h
  rw [filippovAlpha_def, sub_eq_zero, div_eq_one_iff_eq hsub, map_sub]
  constructor
  · intro heq; linarith
  · intro hv2; linarith

/-- Under `gx v₂ < gx v₁`, `filippovAlpha gx v₁ v₂ < 0` precisely characterizes `gx v₁ < 0`
(exit to mode 1 when `gx v₂ < gx v₁ < 0`). -/
theorem filippovAlpha_lt_zero_iff_of_lt {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (h : gx v₂ < gx v₁) :
    filippovAlpha gx v₁ v₂ < 0 ↔ gx v₁ < 0 := by
  have hpos : 0 < gx (v₁ - v₂) := by
    rw [map_sub]
    linarith
  rw [filippovAlpha_def]
  exact ⟨fun hlt ↦ by_contra fun hge ↦
      not_lt.mpr (div_nonneg (not_lt.mp hge) (le_of_lt hpos)) hlt,
    fun hv1 ↦ div_neg_of_neg_of_pos hv1 hpos⟩

/-- Under `gx v₂ < gx v₁`, `1 < filippovAlpha gx v₁ v₂` precisely characterizes `0 < gx v₂`
(exit to mode 2 when `0 < gx v₂ < gx v₁`). -/
theorem one_lt_filippovAlpha_iff_of_lt {gx : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} (h : gx v₂ < gx v₁) :
    1 < filippovAlpha gx v₁ v₂ ↔ 0 < gx v₂ := by
  have hpos : 0 < gx (v₁ - v₂) := by
    rw [map_sub]
    linarith
  rw [filippovAlpha_def, one_lt_div hpos, map_sub]
  constructor
  · intro hlt; linarith
  · intro hv2; linarith

end ExitConditions

/-! ### 5. Index-2 Sliding DAE Reformulation -/

section SlidingDAE

variable {n : ℕ} {U_space : Type*}

/-- Gradient vector `g_x(x)^T ∈ EuclideanSpace ℝ (Fin n)` associated via Riesz representation to a
continuous linear functional `gx : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ`. -/
noncomputable def gradVec (gx : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm gx

theorem gradVec_def (gx : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    gradVec gx = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm gx := rfl

@[simp]
theorem inner_gradVec_left (gx : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪gradVec gx, v⟫_ℝ = gx v :=
  InnerProductSpace.toDual_symm_apply

@[simp]
theorem apply_gradVec (gx : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    gx (gradVec gx) = ‖gradVec gx‖ ^ 2 := by
  rw [← inner_gradVec_left, real_inner_self_eq_norm_sq]

theorem gradVec_ne_zero_iff (gx : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    gradVec gx ≠ 0 ↔ gx ≠ 0 :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.map_ne_zero_iff

/-- A trajectory `(x, z)` solves the index-2 sliding differential-algebraic system
`x'(t) = f_F(x(t), u(t)) + g_x(x(t))^T z(t)` and `0 = g(x(t))` on a time set `T : Set ℝ`. -/
def IsSlidingDAESolution (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n))
    (u : ℝ → U_space) (T : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → ℝ) : Prop :=
  ∀ t ∈ T, g (x t) = 0 ∧
    HasDerivAt x
      (filippovVectorField (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t)) +
        z t • gradVec (gx (x t))) t

theorem isSlidingDAESolution_def (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n))
    (u : ℝ → U_space) (T : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → ℝ) :
    IsSlidingDAESolution g gx f₁ f₂ u T x z =
      (∀ t ∈ T, g (x t) = 0 ∧
        HasDerivAt x
          (filippovVectorField (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t)) +
            z t • gradVec (gx (x t))) t) := rfl

/-- **Index-2 sliding DAE multiplier vanishing**: if `(x, z)` solves the sliding DAE on an open
set `T`, `g` has Fréchet derivative `gx (x t)` at `x t`, `gx (x t) ≠ 0`, and
`gx (x t) (f₁ (x t) (u t)) ≠ gx (x t) (f₂ (x t) (u t))`, then differentiating `g(x(t)) = 0` forces
`z t = 0`. -/
theorem slidingDAE_multiplier_eq_zero {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U_space} {T : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → ℝ}
    (hT : IsOpen T) (hsol : IsSlidingDAESolution g gx f₁ f₂ u T x z) {t : ℝ} (ht : t ∈ T)
    (hg : HasFDerivAt g (gx (x t)) (x t)) (hgx : gx (x t) ≠ 0)
    (hne : gx (x t) (f₁ (x t) (u t)) ≠ gx (x t) (f₂ (x t) (u t))) :
    z t = 0 := by
  have hev : g ∘ x =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hT.mem_nhds ht] with s hs
    exact (hsol s hs).1
  have hd0 : HasDerivAt (g ∘ x) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hd1 : HasDerivAt (g ∘ x)
      (gx (x t)
        (filippovVectorField (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t)) +
          z t • gradVec (gx (x t)))) t :=
    hg.comp_hasDerivAt t (hsol t ht).2
  have hlin : gx (x t)
      (filippovVectorField (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t)) +
        z t • gradVec (gx (x t))) = 0 :=
    hd1.unique hd0
  rw [map_add, map_smul, smul_eq_mul,
    show gx (x t) (filippovVectorField (gx (x t)).toLinearMap (f₁ (x t) (u t))
      (f₂ (x t) (u t))) =
      (gx (x t)).toLinearMap (filippovVectorField (gx (x t)).toLinearMap (f₁ (x t) (u t))
        (f₂ (x t) (u t))) from rfl,
    map_filippovVectorField_eq_zero hne, zero_add, apply_gradVec] at hlin
  have hgrad : gradVec (gx (x t)) ≠ 0 := (gradVec_ne_zero_iff (gx (x t))).mpr hgx
  have hnorm : ‖gradVec (gx (x t))‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)
  exact (mul_eq_zero.mp hlin).resolve_right hnorm

/-- **Equivalence between the index-2 sliding DAE and the Filippov sliding ODE**: under the
hypotheses of `slidingDAE_multiplier_eq_zero`, `x` has derivative `f_F(x(t), u(t))` at `t`. -/
theorem slidingDAE_hasDerivAt_filippovVectorField {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U_space} {T : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → ℝ}
    (hT : IsOpen T) (hsol : IsSlidingDAESolution g gx f₁ f₂ u T x z) {t : ℝ} (ht : t ∈ T)
    (hg : HasFDerivAt g (gx (x t)) (x t)) (hgx : gx (x t) ≠ 0)
    (hne : gx (x t) (f₁ (x t) (u t)) ≠ gx (x t) (f₂ (x t) (u t))) :
    HasDerivAt x
      (filippovVectorField (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t))) t := by
  have hz : z t = 0 := slidingDAE_multiplier_eq_zero hT hsol ht hg hgx hne
  have hd := (hsol t ht).2
  rwa [hz, zero_smul, add_zero] at hd

/-- Any trajectory remaining on the switching surface whose derivative equals `f_F(x(t), u(t))`
solves the sliding DAE with identically zero algebraic multiplier `z ≡ 0`. -/
theorem hasDerivAt_filippovVectorField_to_slidingDAE {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {gx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → U_space → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → U_space} {T : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsurf : ∀ t ∈ T, g (x t) = 0)
    (hd : ∀ t ∈ T, HasDerivAt x
      (filippovVectorField (gx (x t)).toLinearMap (f₁ (x t) (u t)) (f₂ (x t) (u t))) t) :
    IsSlidingDAESolution g gx f₁ f₂ u T x (fun _ ↦ 0) := by
  intro t ht
  refine ⟨hsurf t ht, ?_⟩
  simpa only [zero_smul, add_zero] using hd t ht

end SlidingDAE

/-! ### 6. Piecewise-Constant Admissible Controls and Optimal Control Problem `(P)` -/

section OptimalControlProblem

/-- Uniform control grid point `t_j = t₀ + j * ((tf - t₀) / N)` on `[t₀, tf]`. -/
noncomputable def controlGrid (t₀ tf : ℝ) (N : ℕ) (j : ℕ) : ℝ :=
  t₀ + (j : ℝ) * ((tf - t₀) / (N : ℝ))

theorem controlGrid_def (t₀ tf : ℝ) (N : ℕ) (j : ℕ) :
    controlGrid t₀ tf N j = t₀ + (j : ℝ) * ((tf - t₀) / (N : ℝ)) := rfl

@[simp]
theorem controlGrid_zero (t₀ tf : ℝ) (N : ℕ) : controlGrid t₀ tf N 0 = t₀ := by
  simp [controlGrid_def]

/-- When `t₀ = 0`, `controlGrid 0 tf N j = j * tf / N`. -/
theorem controlGrid_zero_left (tf : ℝ) (N : ℕ) (j : ℕ) :
    controlGrid 0 tf N j = (j : ℝ) * tf / (N : ℝ) := by
  simp [controlGrid_def, mul_div_assoc]

/-- At `j = N` (`N ≠ 0`), `controlGrid t₀ tf N N = tf`. -/
theorem controlGrid_self (t₀ tf : ℝ) {N : ℕ} (hN : N ≠ 0) : controlGrid t₀ tf N N = tf := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [controlGrid_def, mul_div_cancel₀ _ hNr, add_sub_cancel]

/-- Consecutive grid spacing `t_{j+1} - t_j = (tf - t₀) / N`. -/
theorem controlGrid_succ_sub (t₀ tf : ℝ) (N : ℕ) (j : ℕ) :
    controlGrid t₀ tf N (j + 1) - controlGrid t₀ tf N j = (tf - t₀) / (N : ℝ) := by
  simp only [controlGrid_def, Nat.cast_add, Nat.cast_one]
  ring

/-- When `t₀ ≤ tf`, `controlGrid t₀ tf N` is monotone in `j`. -/
theorem controlGrid_monotone {t₀ tf : ℝ} (h : t₀ ≤ tf) (N : ℕ) :
    Monotone (controlGrid t₀ tf N) := by
  intro i j hij
  have hstep : 0 ≤ (tf - t₀) / (N : ℝ) := div_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg N)
  have hcast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  simp only [controlGrid_def]
  nlinarith

/-- When `t₀ < tf` and `0 < N`, `controlGrid t₀ tf N` is strictly monotone in `j`. -/
theorem controlGrid_strictMono {t₀ tf : ℝ} (h : t₀ < tf) {N : ℕ} (hN : 0 < N) :
    StrictMono (controlGrid t₀ tf N) := by
  intro i j hij
  have hstep : 0 < (tf - t₀) / (N : ℝ) := div_pos (sub_pos.mpr h) (Nat.cast_pos.mpr hN)
  have hcast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  simp only [controlGrid_def]
  nlinarith

/-- Every grid point with `j ≤ N` lies in `[t₀, tf]` when `t₀ ≤ tf` and `N ≠ 0`. -/
theorem controlGrid_mem_Icc {t₀ tf : ℝ} (h : t₀ ≤ tf) {N : ℕ} (hN : N ≠ 0) {j : ℕ}
    (hj : j ≤ N) :
    controlGrid t₀ tf N j ∈ Set.Icc t₀ tf := by
  refine ⟨?_, ?_⟩
  · simpa using controlGrid_monotone h N (Nat.zero_le j)
  · simpa [controlGrid_self t₀ tf hN] using controlGrid_monotone h N hj

/-- Disjoint control subinterval `I_j` for `j : Fin N`: `[t_j, t_{j+1})` for `j.val + 1 < N` and
`[t_j, t_{j+1}]` for `j.val + 1 = N`. -/
noncomputable def controlSubinterval (t₀ tf : ℝ) (N : ℕ) (j : Fin N) : Set ℝ :=
  if j.val + 1 < N then
    Set.Ico (controlGrid t₀ tf N j.val) (controlGrid t₀ tf N (j.val + 1))
  else
    Set.Icc (controlGrid t₀ tf N j.val) (controlGrid t₀ tf N (j.val + 1))

theorem controlSubinterval_def (t₀ tf : ℝ) (N : ℕ) (j : Fin N) :
    controlSubinterval t₀ tf N j =
      if j.val + 1 < N then
        Set.Ico (controlGrid t₀ tf N j.val) (controlGrid t₀ tf N (j.val + 1))
      else
        Set.Icc (controlGrid t₀ tf N j.val) (controlGrid t₀ tf N (j.val + 1)) := rfl

/-- The open subinterval `(t_j, t_{j+1})` is contained in `controlSubinterval t₀ tf N j`. -/
theorem Ioo_subset_controlSubinterval (t₀ tf : ℝ) (N : ℕ) (j : Fin N) :
    Set.Ioo (controlGrid t₀ tf N j.val) (controlGrid t₀ tf N (j.val + 1)) ⊆
      controlSubinterval t₀ tf N j := by
  intro t ht
  rw [controlSubinterval_def]
  split_ifs
  · exact Set.Ioo_subset_Ico_self ht
  · exact Set.Ioo_subset_Icc_self ht

/-- Any point of `controlSubinterval t₀ tf N j` lies in `[t_j, t_{j+1}]`. -/
theorem controlSubinterval_subset_Icc (t₀ tf : ℝ) (N : ℕ) (j : Fin N) :
    controlSubinterval t₀ tf N j ⊆
      Set.Icc (controlGrid t₀ tf N j.val) (controlGrid t₀ tf N (j.val + 1)) := by
  intro t ht
  rw [controlSubinterval_def] at ht
  split_ifs at ht
  · exact Set.Ico_subset_Icc_self ht
  · exact ht

/-- When `t₀ < tf`, distinct control subintervals `controlSubinterval t₀ tf N i` and
`controlSubinterval t₀ tf N j` (`i ≠ j`) are disjoint. -/
theorem disjoint_controlSubinterval {t₀ tf : ℝ} (h : t₀ < tf) {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) :
    Disjoint (controlSubinterval t₀ tf N i) (controlSubinterval t₀ tf N j) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hsm : StrictMono (controlGrid t₀ tf N) := controlGrid_strictMono h hN
  suffices hlt : ∀ {a b : Fin N}, a < b →
      Disjoint (controlSubinterval t₀ tf N a) (controlSubinterval t₀ tf N b) by
    rcases lt_trichotomy i j with h1 | rfl | h2
    · exact hlt h1
    · exact (hij rfl).elim
    · exact (hlt h2).symm
  intro a b hab
  have ha_lt : a.val < b.val := hab
  have hb_isLt : b.val < N := b.isLt
  have ha1 : a.val + 1 < N := by omega
  refine Set.disjoint_left.mpr fun t hta htb ↦ ?_
  rw [controlSubinterval_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot ha1).elim] at hta
  have htb_cc := controlSubinterval_subset_Icc t₀ tf N b htb
  have hle : controlGrid t₀ tf N (a.val + 1) ≤ controlGrid t₀ tf N b.val :=
    hsm.monotone (Nat.succ_le_of_lt ha_lt)
  linarith [hta.2, htb_cc.1]

/-- Piecewise-constant control evaluation `u(t) = ∑ j, 1_{I_j}(t) • u^N(j)` on `ℝ → U_space`. -/
noncomputable def evalPiecewiseControl {U_space : Type*} [AddCommMonoid U_space] (t₀ tf : ℝ)
    (N : ℕ) (uN : Fin N → U_space) (t : ℝ) : U_space :=
  ∑ j : Fin N, Set.indicator (controlSubinterval t₀ tf N j) (fun _ ↦ uN j) t

theorem evalPiecewiseControl_def {U_space : Type*} [AddCommMonoid U_space] (t₀ tf : ℝ) (N : ℕ)
    (uN : Fin N → U_space) (t : ℝ) :
    evalPiecewiseControl t₀ tf N uN t =
      ∑ j : Fin N, Set.indicator (controlSubinterval t₀ tf N j) (fun _ ↦ uN j) t := rfl

/-- On any `t ∈ controlSubinterval t₀ tf N j` when `t₀ < tf`, `evalPiecewiseControl` equals
`uN j`. -/
theorem evalPiecewiseControl_eq_of_mem {U_space : Type*} [AddCommMonoid U_space]
    {t₀ tf : ℝ} (h : t₀ < tf) (N : ℕ) (uN : Fin N → U_space) {j : Fin N} {t : ℝ}
    (ht : t ∈ controlSubinterval t₀ tf N j) :
    evalPiecewiseControl t₀ tf N uN t = uN j := by
  rw [evalPiecewiseControl_def, Finset.sum_eq_single j]
  · exact Set.indicator_of_mem ht _
  · intro i _ hij
    exact Set.indicator_of_notMem
      (Set.disjoint_left.mp (disjoint_controlSubinterval h hij.symm) ht) _
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- On every open subinterval `(t_j, t_{j+1})` when `t₀ < tf`, `evalPiecewiseControl` equals
`uN j`. -/
theorem evalPiecewiseControl_eq_on_Ioo {U_space : Type*} [AddCommMonoid U_space]
    {t₀ tf : ℝ} (h : t₀ < tf) (N : ℕ) (uN : Fin N → U_space) {j : Fin N} {t : ℝ}
    (ht : t ∈ Set.Ioo (controlGrid t₀ tf N j.val) (controlGrid t₀ tf N (j.val + 1))) :
    evalPiecewiseControl t₀ tf N uN t = uN j :=
  evalPiecewiseControl_eq_of_mem h N uN (Ioo_subset_controlSubinterval t₀ tf N j ht)

/-- Left-hand limit `u(t_k^-) = u^N(k - 1)` at every interior grid point `t_k` (`1 ≤ k < N`). -/
theorem tendsto_evalPiecewiseControl_nhdsLT {U_space : Type*} [AddCommMonoid U_space]
    [TopologicalSpace U_space] {t₀ tf : ℝ} (h : t₀ < tf) {N : ℕ} (uN : Fin N → U_space)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    Tendsto (evalPiecewiseControl t₀ tf N uN)
      (𝓝[<] controlGrid t₀ tf N k) (𝓝 (uN ⟨k - 1, by omega⟩)) := by
  have hsm : StrictMono (controlGrid t₀ tf N) := controlGrid_strictMono h (by omega)
  have hlt : controlGrid t₀ tf N (k - 1) < controlGrid t₀ tf N k := hsm (by omega)
  have hev : evalPiecewiseControl t₀ tf N uN =ᶠ[𝓝[<] controlGrid t₀ tf N k]
      fun _ ↦ uN ⟨k - 1, by omega⟩ := by
    have hmem : Set.Ioo (controlGrid t₀ tf N (k - 1)) (controlGrid t₀ tf N k) ∈
        𝓝[<] controlGrid t₀ tf N k := Ioo_mem_nhdsLT hlt
    filter_upwards [hmem] with t ht
    have hsucc : k - 1 + 1 = k := by omega
    exact evalPiecewiseControl_eq_on_Ioo h N uN (j := ⟨k - 1, by omega⟩) (by simpa [hsucc] using ht)
  exact tendsto_const_nhds.congr' hev.symm

/-- Right-hand limit `u(t_k^+) = u^N(k)` at every interior grid point `t_k` (`k < N`). -/
theorem tendsto_evalPiecewiseControl_nhdsGT {U_space : Type*} [AddCommMonoid U_space]
    [TopologicalSpace U_space] {t₀ tf : ℝ} (h : t₀ < tf) {N : ℕ} (uN : Fin N → U_space)
    {k : ℕ} (hkN : k < N) :
    Tendsto (evalPiecewiseControl t₀ tf N uN)
      (𝓝[>] controlGrid t₀ tf N k) (𝓝 (uN ⟨k, hkN⟩)) := by
  have hsm : StrictMono (controlGrid t₀ tf N) := controlGrid_strictMono h (by omega)
  have hlt : controlGrid t₀ tf N k < controlGrid t₀ tf N (k + 1) := hsm (by omega)
  have hev : evalPiecewiseControl t₀ tf N uN =ᶠ[𝓝[>] controlGrid t₀ tf N k]
      fun _ ↦ uN ⟨k, hkN⟩ := by
    have hmem : Set.Ioo (controlGrid t₀ tf N k) (controlGrid t₀ tf N (k + 1)) ∈
        𝓝[>] controlGrid t₀ tf N k := Ioo_mem_nhdsGT hlt
    filter_upwards [hmem] with t ht
    exact evalPiecewiseControl_eq_on_Ioo h N uN (j := ⟨k, hkN⟩) ht
  exact tendsto_const_nhds.congr' hev.symm

/-- `evalPiecewiseControl` commutes with scalar multiplication and addition. -/
theorem evalPiecewiseControl_smul {U_space : Type*} [AddCommMonoid U_space] [Module ℝ U_space]
    (t₀ tf : ℝ) (N : ℕ) (a : ℝ) (uN : Fin N → U_space) :
    evalPiecewiseControl t₀ tf N (a • uN) = a • evalPiecewiseControl t₀ tf N uN := by
  ext t
  simp only [evalPiecewiseControl_def, Pi.smul_apply, Finset.smul_sum, Set.indicator_smul]

theorem evalPiecewiseControl_add {U_space : Type*} [AddCommMonoid U_space]
    (t₀ tf : ℝ) (N : ℕ) (uN vN : Fin N → U_space) :
    evalPiecewiseControl t₀ tf N (uN + vN) =
      evalPiecewiseControl t₀ tf N uN + evalPiecewiseControl t₀ tf N vN := by
  ext t
  simp only [evalPiecewiseControl_def, Pi.add_apply, Finset.sum_add_distrib, Set.indicator_add]

/-- Admissibility predicate for a discrete control sequence `uN : Fin N → U_space`. -/
def IsAdmissibleDiscreteControl {U_space : Type*} {N : ℕ} (U : Set U_space)
    (uN : Fin N → U_space) : Prop :=
  ∀ j : Fin N, uN j ∈ U

theorem isAdmissibleDiscreteControl_def {U_space : Type*} {N : ℕ} (U : Set U_space)
    (uN : Fin N → U_space) :
    IsAdmissibleDiscreteControl U uN = (∀ j : Fin N, uN j ∈ U) := rfl

@[simp]
theorem isAdmissibleDiscreteControl_iff {U_space : Type*} {N : ℕ} {U : Set U_space}
    {uN : Fin N → U_space} :
    IsAdmissibleDiscreteControl U uN ↔ ∀ j : Fin N, uN j ∈ U := Iff.rfl

/-- The set of admissible discrete control sequences `{uN : Fin N → U_space | ∀ j, uN j ∈ U}`. -/
def admissibleDiscreteControlSet {U_space : Type*} (N : ℕ) (U : Set U_space) :
    Set (Fin N → U_space) :=
  {uN | IsAdmissibleDiscreteControl U uN}

theorem admissibleDiscreteControlSet_def {U_space : Type*} (N : ℕ) (U : Set U_space) :
    admissibleDiscreteControlSet N U = {uN | IsAdmissibleDiscreteControl U uN} := rfl

@[simp]
theorem mem_admissibleDiscreteControlSet_iff {U_space : Type*} {N : ℕ} {U : Set U_space}
    {uN : Fin N → U_space} :
    uN ∈ admissibleDiscreteControlSet N U ↔ ∀ j : Fin N, uN j ∈ U := Iff.rfl

/-- The set of admissible piecewise-constant control functions `𝒰` on `[t₀, tf]`. -/
noncomputable def admissibleControlFunctionSet {U_space : Type*} [AddCommMonoid U_space]
    (t₀ tf : ℝ) (N : ℕ) (U : Set U_space) : Set (ℝ → U_space) :=
  evalPiecewiseControl t₀ tf N '' admissibleDiscreteControlSet N U

theorem admissibleControlFunctionSet_def {U_space : Type*} [AddCommMonoid U_space]
    (t₀ tf : ℝ) (N : ℕ) (U : Set U_space) :
    admissibleControlFunctionSet t₀ tf N U =
      evalPiecewiseControl t₀ tf N '' admissibleDiscreteControlSet N U := rfl

/-- When `U` is convex, both `admissibleDiscreteControlSet N U` and
`admissibleControlFunctionSet t₀ tf N U` are convex. -/
theorem convex_admissibleDiscreteControlSet {U_space : Type*} [AddCommMonoid U_space]
    [Module ℝ U_space] {N : ℕ} {U : Set U_space} (hU : Convex ℝ U) :
    Convex ℝ (admissibleDiscreteControlSet N U) := by
  intro uN huN vN hvN a b ha hb hab j
  exact hU (huN j) (hvN j) ha hb hab

theorem convex_admissibleControlFunctionSet {U_space : Type*} [AddCommMonoid U_space]
    [Module ℝ U_space] (t₀ tf : ℝ) (N : ℕ) {U : Set U_space} (hU : Convex ℝ U) :
    Convex ℝ (admissibleControlFunctionSet t₀ tf N U) := by
  rintro _ ⟨uN, huN, rfl⟩ _ ⟨vN, hvN, rfl⟩ a b ha hb hab
  refine ⟨a • uN + b • vN, convex_admissibleDiscreteControlSet hU huN hvN ha hb hab, ?_⟩
  rw [evalPiecewiseControl_add, evalPiecewiseControl_smul, evalPiecewiseControl_smul]

/-- Reduced objective functional `F̄₀(u) = φ(x^u(t_f))` for problem `(P)`. -/
def reducedObjective {X_space C_space : Type*} (φ : X_space → ℝ)
    (stateAtFinal : C_space → X_space) (u : C_space) : ℝ :=
  φ (stateAtFinal u)

@[simp]
theorem reducedObjective_apply {X_space C_space : Type*} (φ : X_space → ℝ)
    (stateAtFinal : C_space → X_space) (u : C_space) :
    reducedObjective φ stateAtFinal u = φ (stateAtFinal u) := rfl

/-- Reduced terminal equality constraint functional `ḡ¹_i(u) = g¹_i(x^u(t_f))` for `i ∈ E`. -/
def reducedEqConstraint {X_space C_space ιE : Type*} (g₁ : ιE → X_space → ℝ)
    (stateAtFinal : C_space → X_space) (i : ιE) (u : C_space) : ℝ :=
  g₁ i (stateAtFinal u)

@[simp]
theorem reducedEqConstraint_apply {X_space C_space ιE : Type*} (g₁ : ιE → X_space → ℝ)
    (stateAtFinal : C_space → X_space) (i : ιE) (u : C_space) :
    reducedEqConstraint g₁ stateAtFinal i u = g₁ i (stateAtFinal u) := rfl

/-- Reduced terminal inequality constraint functional `ḡ²_j(u) = g²_j(x^u(t_f))` for `j ∈ I`. -/
def reducedIneqConstraint {X_space C_space ιI : Type*} (g₂ : ιI → X_space → ℝ)
    (stateAtFinal : C_space → X_space) (j : ιI) (u : C_space) : ℝ :=
  g₂ j (stateAtFinal u)

@[simp]
theorem reducedIneqConstraint_apply {X_space C_space ιI : Type*} (g₂ : ιI → X_space → ℝ)
    (stateAtFinal : C_space → X_space) (j : ιI) (u : C_space) :
    reducedIneqConstraint g₂ stateAtFinal j u = g₂ j (stateAtFinal u) := rfl

/-- Feasibility predicate for the reduced optimal control problem `(P)`: `u ∈ U_set`,
`ḡ¹_i(u) = 0` for all `i ∈ E`, and `ḡ²_j(u) ≤ 0` for all `j ∈ I`. -/
def IsFeasibleControl {X_space C_space ιE ιI : Type*} (U_set : Set C_space)
    (g₁ : ιE → X_space → ℝ) (g₂ : ιI → X_space → ℝ)
    (stateAtFinal : C_space → X_space) (u : C_space) : Prop :=
  u ∈ U_set ∧ (∀ i, reducedEqConstraint g₁ stateAtFinal i u = 0) ∧
    (∀ j, reducedIneqConstraint g₂ stateAtFinal j u ≤ 0)

@[simp]
theorem isFeasibleControl_iff {X_space C_space ιE ιI : Type*} {U_set : Set C_space}
    {g₁ : ιE → X_space → ℝ} {g₂ : ιI → X_space → ℝ}
    {stateAtFinal : C_space → X_space} {u : C_space} :
    IsFeasibleControl U_set g₁ g₂ stateAtFinal u ↔
      u ∈ U_set ∧ (∀ i, g₁ i (stateAtFinal u) = 0) ∧
        (∀ j, g₂ j (stateAtFinal u) ≤ 0) := Iff.rfl

/-- Global optimality predicate for the optimal control problem `(P)`: `uStar` is feasible and
minimizes `F̄₀(u) = φ(x^u(t_f))` over all feasible controls `u`. -/
def IsOptimalControl {X_space C_space ιE ιI : Type*} (U_set : Set C_space)
    (φ : X_space → ℝ) (g₁ : ιE → X_space → ℝ) (g₂ : ιI → X_space → ℝ)
    (stateAtFinal : C_space → X_space) (uStar : C_space) : Prop :=
  IsFeasibleControl U_set g₁ g₂ stateAtFinal uStar ∧
    ∀ u, IsFeasibleControl U_set g₁ g₂ stateAtFinal u →
      reducedObjective φ stateAtFinal uStar ≤ reducedObjective φ stateAtFinal u

@[simp]
theorem isOptimalControl_iff {X_space C_space ιE ιI : Type*} {U_set : Set C_space}
    {φ : X_space → ℝ} {g₁ : ιE → X_space → ℝ} {g₂ : ιI → X_space → ℝ}
    {stateAtFinal : C_space → X_space} {uStar : C_space} :
    IsOptimalControl U_set φ g₁ g₂ stateAtFinal uStar ↔
      IsFeasibleControl U_set g₁ g₂ stateAtFinal uStar ∧
        ∀ u, IsFeasibleControl U_set g₁ g₂ stateAtFinal u →
          φ (stateAtFinal uStar) ≤ φ (stateAtFinal u) := Iff.rfl

end OptimalControlProblem

/-! ### 7. Non-Degenerate Two-Dimensional Sliding-Mode Witness -/

section ConcreteWitness

/-- Non-degenerate two-dimensional sliding-mode witness on `EuclideanSpace ℝ (Fin 2)` with
switching function `g(x) = x₀`, `f¹(x, u) = (1, u)`, and `f²(x, u) = (-1, -u)`: every point on
`Σ = {x₀ = 0}` exhibits attracting sliding with `α = 1 / 2`, `f_F = 0`, nonvanishing gradient
`g_x(x)^T ≠ 0`, and unique zero DAE multiplier `z(t) = 0`. -/
theorem twoDim_slidingMode_witness (u : ℝ) :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let gx : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun _ ↦ EuclideanSpace.proj 0
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ w ↦ !₂[1, w]
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ w ↦ !₂[-1, -w]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    x₀ ∈ switchingSurface g ∧
    IsAttractingSliding (gx x₀).toLinearMap (f₁ x₀ u) (f₂ x₀ u) ∧
    ODE.IsFilippovAttracting (gx x₀).toLinearMap (f₂ x₀ u) (f₁ x₀ u) ∧
    filippovAlpha (gx x₀).toLinearMap (f₁ x₀ u) (f₂ x₀ u) = (1 / 2 : ℝ) ∧
    filippovVectorField (gx x₀).toLinearMap (f₁ x₀ u) (f₂ x₀ u) = 0 ∧
    gradVec (gx x₀) ≠ 0 ∧
    IsSlidingDAESolution g gx f₁ f₂ (fun _ ↦ u) Set.univ (fun _ ↦ x₀) (fun _ ↦ 0) := by
  dsimp only
  have hg1 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap !₂[1, u] = 1 := by
    simp
  have hg2 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap !₂[-1, -u] = -1 := by
    simp
  have hsub : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
      (!₂[1, u] - !₂[-1, -u]) = 2 := by
    rw [map_sub, hg1, hg2]
    norm_num
  have hatt : IsAttractingSliding (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
      !₂[1, u] !₂[-1, -u] := by
    rw [isAttractingSliding_iff, hg1, hg2]
    norm_num
  have halpha : filippovAlpha (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
      !₂[1, u] !₂[-1, -u] = (1 / 2 : ℝ) := by
    rw [filippovAlpha_def, hg1, hsub]
  have hvec : filippovVectorField (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
      !₂[1, u] !₂[-1, -u] = 0 := by
    rw [filippovVectorField_def, halpha]
    ext i
    fin_cases i <;> simp <;> ring
  have hgx_ne : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ≠ 0 := by
    intro h0
    have := DFunLike.congr_fun h0 (!₂[1, u] : EuclideanSpace ℝ (Fin 2))
    simp at this
  refine ⟨?_, hatt, isAttractingSliding_iff_isFilippovAttracting.mp hatt, halpha, hvec,
    (gradVec_ne_zero_iff _).mpr hgx_ne, ?_⟩
  · simp [switchingSurface_def]
  · intro t _
    refine ⟨by simp, ?_⟩
    rw [hvec, zero_smul, add_zero]
    exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))

end ConcreteWitness

end Papers.arxiv_2101_05829
