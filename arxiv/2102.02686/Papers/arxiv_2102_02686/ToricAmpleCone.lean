module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.ToricGITFoundations

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Convex.Cone.FiniteGeneration
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Numerical Ampleness, Picard Sublattice, and the Toric Nef and Ample Cones

This module formalizes under standard Lean axioms Section 4.2 and Proposition 6.1 of Chi-yu
Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`).

## Main declarations

- **Numerical Cartier & ampleness criteria and Picard freeness**:
  `IsNefPicardClass`, `IsAmplePicardClass`, `IsNefCartierDivisor`, `IsAmpleCartierDivisor`,
  `IsAmpleClass`, `IsProjectiveToricFan`, `mem_range_divisorOfSupportFunction_iff_maximal`,
  `rayGenerator_eq_iff_sub_mem_conePerpSubgroup`, `isAmplePicardClass_tfae_of_isComplete`,
  `picardConeZeroSubgroup`, `picardSublatticeEquiv`, `module_free_toricPicardGroup`,
  `isComplete_module_free_toricPicardGroup`.
- **The nef cone and ample cone in $\mathrm{Pic}(X_\Phi)_{\mathbb{R}}$**:
  `PicardRat`, `PicardReal`, `picardToReal`, `isIntegralLattice_picardToReal`, `nefCone`,
  `ampleCone`, `nefCone_eq_hull_nef`, `isLatticeRational_nefCone`, `isToricCone_nefCone`,
  `nefCone_inter_neg_eq_singleton_zero`, `nonempty_ampleCone`, `span_nefCone_eq_top`,
  `isAmplePicardClass_iff_mem_ampleCone`, `ampleCone_eq_convexConeHull_ample`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 4.2: Theorem 4.2 (`\label{numampleness}`), Corollary 4.3 (`\label{Pic_free}`),
  Theorem 4.4 (`\label{nef_and_ample_cone_thm}`).
- Section 6.2: Proposition 6.1 (`\label{Pic_sublattice}`).

## Formalization notes

None.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Multiplicative TauCeti TauCeti.Toric
open scoped Pointwise TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Numerical Cartier & Ampleness Criteria, Picard Sublattice, and Picard Freeness -/

section NumericalAmplenessAndPicard

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Adding `Φ.ofCharacter m₀` preserves upper convexity. -/
theorem isUpperConvex_add_ofCharacter (Φ : Fan i) (ψ : Φ.SupportFunction) (m₀ : N →+ ℤ) :
    (ψ + Φ.ofCharacter m₀).IsUpperConvex ↔ ψ.IsUpperConvex := by
  have hcancel : ψ + (Φ.ofCharacter m₀ + Φ.ofCharacter (-m₀)) = ψ :=
    Φ.divisorOfSupportFunction_injective (by simp [map_add, Φ.divisorOfSupportFunction_ofCharacter])
  refine ⟨fun h ↦ ?_, fun h ↦ h.add (Fan.SupportFunction.isUpperConvex_ofCharacter Φ m₀)⟩
  have h' := h.add (Fan.SupportFunction.isUpperConvex_ofCharacter Φ (-m₀))
  rwa [add_assoc, hcancel] at h'

/-- Adding `Φ.ofCharacter m₀` preserves strict upper convexity across all cones. -/
theorem isStrictlyUpperConvex_add_ofCharacter (Φ : Fan i) (ψ : Φ.SupportFunction) (m₀ : N →+ ℤ) :
    (ψ + Φ.ofCharacter m₀).IsStrictlyUpperConvex ↔ ψ.IsStrictlyUpperConvex := by
  have hcancel : ψ + (Φ.ofCharacter m₀ + Φ.ofCharacter (-m₀)) = ψ :=
    Φ.divisorOfSupportFunction_injective (by simp [map_add, Φ.divisorOfSupportFunction_ofCharacter])
  have haux (φ : Φ.SupportFunction) (m : N →+ ℤ) (hφ : φ.IsStrictlyUpperConvex) :
      (φ + Φ.ofCharacter m).IsStrictlyUpperConvex := by
    rw [Fan.SupportFunction.isStrictlyUpperConvex_iff] at hφ ⊢
    intro σ hσ; obtain ⟨m_σ, h_eq, h_lt⟩ := hφ σ hσ
    refine ⟨m_σ - m, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · simp [Fan.SupportFunction.add_apply, h_eq x hx, sub_eq_add_neg]
    · simp only [Fan.SupportFunction.add_apply, Fan.ofCharacter_apply, map_sub, LinearMap.sub_apply]
      linarith [h_lt y hy]
  exact ⟨fun h ↦ by have h' := haux _ (-m₀) h; rwa [add_assoc, hcancel] at h', haux ψ m₀⟩

/-- Adding `Φ.ofCharacter m₀` preserves strict upper convexity on maximal cones. -/
theorem isStrictlyUpperConvexOnMaximal_add_ofCharacter (Φ : Fan i) (ψ : Φ.SupportFunction)
    (m₀ : N →+ ℤ) :
    (ψ + Φ.ofCharacter m₀).IsStrictlyUpperConvexOnMaximal ↔
      ψ.IsStrictlyUpperConvexOnMaximal := by
  have hcancel : ψ + (Φ.ofCharacter m₀ + Φ.ofCharacter (-m₀)) = ψ :=
    Φ.divisorOfSupportFunction_injective (by simp [map_add, Φ.divisorOfSupportFunction_ofCharacter])
  have haux (φ : Φ.SupportFunction) (m : N →+ ℤ) (hφ : φ.IsStrictlyUpperConvexOnMaximal) :
      (φ + Φ.ofCharacter m).IsStrictlyUpperConvexOnMaximal := by
    rw [Fan.SupportFunction.isStrictlyUpperConvexOnMaximal_iff] at hφ ⊢
    refine ⟨(isUpperConvex_add_ofCharacter Φ φ m).mpr hφ.1, fun σ hσ ↦ ?_⟩
    obtain ⟨m_σ, h_eq, h_lt⟩ := hφ.2 σ hσ
    refine ⟨m_σ - m, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · simp [Fan.SupportFunction.add_apply, h_eq x hx, sub_eq_add_neg]
    · simp only [Fan.SupportFunction.add_apply, Fan.ofCharacter_apply, map_sub, LinearMap.sub_apply]
      linarith [h_lt y hy]
  exact ⟨fun h ↦ by have h' := haux _ (-m₀) h; rwa [add_assoc, hcancel] at h', haux ψ m₀⟩

/-- A Picard class `p : Φ.ToricPicardGroup` is *nef* when its representing support functions are
upper convex. -/
def IsNefPicardClass (Φ : Fan i) (p : Φ.ToricPicardGroup) : Prop :=
  ∃ ψ : Φ.SupportFunction, Φ.toToricPicardGroup ψ = p ∧ ψ.IsUpperConvex

theorem isNefPicardClass_def (Φ : Fan i) (p : Φ.ToricPicardGroup) :
    IsNefPicardClass Φ p =
      ∃ ψ : Φ.SupportFunction, Φ.toToricPicardGroup ψ = p ∧ ψ.IsUpperConvex := by rfl

@[simp, grind =]
theorem isNefPicardClass_toToricPicardGroup (Φ : Fan i) (ψ : Φ.SupportFunction) :
    IsNefPicardClass Φ (Φ.toToricPicardGroup ψ) ↔ ψ.IsUpperConvex := by
  refine ⟨fun ⟨φ, hφ, huc⟩ ↦ ?_, fun h ↦ ⟨ψ, rfl, h⟩⟩
  have h0 : Φ.toToricPicardGroup (φ - ψ) = 0 := by rw [map_sub, hφ, sub_self]
  obtain ⟨m, hm⟩ := (Φ.toToricPicardGroup_eq_zero_iff).mp h0
  rwa [eq_add_of_sub_eq hm.symm, ← add_comm ψ, Φ.ofCharacterHom_apply,
    isUpperConvex_add_ofCharacter] at huc

/-- A Picard class `p : Φ.ToricPicardGroup` is *ample* when its representing support functions are
strictly upper convex on maximal cones of `Φ`. -/
def IsAmplePicardClass (Φ : Fan i) (p : Φ.ToricPicardGroup) : Prop :=
  ∃ ψ : Φ.SupportFunction, Φ.toToricPicardGroup ψ = p ∧ ψ.IsStrictlyUpperConvexOnMaximal

theorem isAmplePicardClass_def (Φ : Fan i) (p : Φ.ToricPicardGroup) :
    IsAmplePicardClass Φ p = ∃ ψ : Φ.SupportFunction,
      Φ.toToricPicardGroup ψ = p ∧ ψ.IsStrictlyUpperConvexOnMaximal := by rfl

@[simp, grind =]
theorem isAmplePicardClass_toToricPicardGroup (Φ : Fan i) (ψ : Φ.SupportFunction) :
    IsAmplePicardClass Φ (Φ.toToricPicardGroup ψ) ↔ ψ.IsStrictlyUpperConvexOnMaximal := by
  refine ⟨fun ⟨φ, hφ, hsc⟩ ↦ ?_, fun h ↦ ⟨ψ, rfl, h⟩⟩
  have h0 : Φ.toToricPicardGroup (φ - ψ) = 0 := by rw [map_sub, hφ, sub_self]
  obtain ⟨m, hm⟩ := (Φ.toToricPicardGroup_eq_zero_iff).mp h0
  rwa [eq_add_of_sub_eq hm.symm, ← add_comm ψ, Φ.ofCharacterHom_apply,
    isStrictlyUpperConvexOnMaximal_add_ofCharacter] at hsc

theorem IsAmplePicardClass.isNefPicardClass {Φ : Fan i} {p : Φ.ToricPicardGroup}
    (hp : IsAmplePicardClass Φ p) : IsNefPicardClass Φ p := by
  obtain ⟨ψ, rfl, hψ⟩ := hp
  exact ⟨ψ, rfl, (Fan.SupportFunction.isStrictlyUpperConvexOnMaximal_iff.mp hψ).1⟩

/-- A Weil divisor `D : Φ.Ray →₀ ℤ` is a *nef Cartier divisor* when it arises from an upper-convex
support function. -/
def IsNefCartierDivisor (Φ : Fan i) (D : Φ.Ray →₀ ℤ) : Prop :=
  ∃ ψ : Φ.SupportFunction, Φ.divisorOfSupportFunction ψ = D ∧ ψ.IsUpperConvex

theorem isNefCartierDivisor_def (Φ : Fan i) (D : Φ.Ray →₀ ℤ) :
    IsNefCartierDivisor Φ D =
      ∃ ψ : Φ.SupportFunction, Φ.divisorOfSupportFunction ψ = D ∧ ψ.IsUpperConvex := by rfl

@[simp, grind =]
theorem isNefCartierDivisor_divisorOfSupportFunction (Φ : Fan i) (ψ : Φ.SupportFunction) :
    IsNefCartierDivisor Φ (Φ.divisorOfSupportFunction ψ) ↔ ψ.IsUpperConvex :=
  ⟨fun ⟨_, hφ, huc⟩ ↦ Φ.divisorOfSupportFunction_injective hφ ▸ huc, fun h ↦ ⟨ψ, rfl, h⟩⟩

/-- A Weil divisor `D : Φ.Ray →₀ ℤ` is an *ample Cartier divisor* when it arises from a support
function strictly upper convex on maximal cones of `Φ`. -/
def IsAmpleCartierDivisor (Φ : Fan i) (D : Φ.Ray →₀ ℤ) : Prop :=
  ∃ ψ : Φ.SupportFunction, Φ.divisorOfSupportFunction ψ = D ∧ ψ.IsStrictlyUpperConvexOnMaximal

theorem isAmpleCartierDivisor_def (Φ : Fan i) (D : Φ.Ray →₀ ℤ) :
    IsAmpleCartierDivisor Φ D = ∃ ψ : Φ.SupportFunction,
      Φ.divisorOfSupportFunction ψ = D ∧ ψ.IsStrictlyUpperConvexOnMaximal := by rfl

@[simp, grind =]
theorem isAmpleCartierDivisor_divisorOfSupportFunction (Φ : Fan i) (ψ : Φ.SupportFunction) :
    IsAmpleCartierDivisor Φ (Φ.divisorOfSupportFunction ψ) ↔ ψ.IsStrictlyUpperConvexOnMaximal :=
  ⟨fun ⟨_, hφ, hsc⟩ ↦ Φ.divisorOfSupportFunction_injective hφ ▸ hsc, fun h ↦ ⟨ψ, rfl, h⟩⟩

/-- A divisor class `c : Φ.ToricClassGroup` is *ample* when it is the image of an ample Picard
class under `Φ.picardToClassGroupHom`. -/
def IsAmpleClass (Φ : Fan i) (c : Φ.ToricClassGroup) : Prop :=
  ∃ p : Φ.ToricPicardGroup, IsAmplePicardClass Φ p ∧ Φ.picardToClassGroupHom p = c

theorem isAmpleClass_def (Φ : Fan i) (c : Φ.ToricClassGroup) :
    IsAmpleClass Φ c =
      ∃ p : Φ.ToricPicardGroup, IsAmplePicardClass Φ p ∧ Φ.picardToClassGroupHom p = c := by rfl

@[simp, grind =]
theorem isAmpleClass_picardToClassGroupHom (Φ : Fan i) (p : Φ.ToricPicardGroup) :
    IsAmpleClass Φ (Φ.picardToClassGroupHom p) ↔ IsAmplePicardClass Φ p :=
  ⟨fun ⟨_, hq, heq⟩ ↦ Φ.picardToClassGroupHom_injective heq ▸ hq, fun h ↦ ⟨p, h, rfl⟩⟩

/-- A finite fan `Φ` defines a *projective toric variety* when `Φ` is complete and admits an ample
Picard class. -/
def IsProjectiveToricFan (Φ : Fan i) : Prop :=
  Φ.IsComplete ∧ ∃ p : Φ.ToricPicardGroup, IsAmplePicardClass Φ p

theorem isProjectiveToricFan_def (Φ : Fan i) :
    IsProjectiveToricFan Φ = (Φ.IsComplete ∧ ∃ p : Φ.ToricPicardGroup, IsAmplePicardClass Φ p) :=
  by rfl

@[grind =]
theorem isProjectiveToricFan_iff (Φ : Fan i) :
    IsProjectiveToricFan Φ ↔ Φ.IsComplete ∧ ∃ p : Φ.ToricPicardGroup, IsAmplePicardClass Φ p :=
  by rfl

theorem IsProjectiveToricFan.isComplete {Φ : Fan i} (h : IsProjectiveToricFan Φ) : Φ.IsComplete :=
  h.1

theorem IsProjectiveToricFan.exists_ample {Φ : Fan i} (h : IsProjectiveToricFan Φ) :
    ∃ p : Φ.ToricPicardGroup, IsAmplePicardClass Φ p := h.2

/-! #### Complete-Fan Geometry: Full-Dimensionality and Intersection of Maximal Cones -/

private noncomputable def toPolyhedralFanAlong (Φ : Fan i) {E : Type*} [AddCommGroup E]
    [Module ℝ E] (e : V ≃ₗ[ℝ] E) : Convex.PolyhedralFan E where
  cones := PointedCone.map (e : V →ₗ[ℝ] E) '' Φ.cones
  finite_cones := Φ.finite_cones.image _
  isFG := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact (Φ.isToricCone hσ).fg.map ((e : V →ₗ[ℝ] E).restrictScalars (Nonneg ℝ))
  salient := by rintro _ ⟨σ, hσ, rfl⟩; exact (Φ.isToricCone hσ).salient.map e.injective
  mem_of_isFaceOf := by
    rintro _ τ ⟨σ, hσ, rfl⟩ hτ
    refine ⟨τ.map (e.symm : E →ₗ[ℝ] V), Φ.mem_of_isFaceOf hσ ?_, ?_⟩
    · have hmap := hτ.map (e.symm : E →ₗ[ℝ] V) e.symm.injective
      rwa [PointedCone.map_map, e.symm_comp, PointedCone.map_id] at hmap
    · rw [PointedCone.map_map, e.comp_symm, PointedCone.map_id]
  inf_isFaceOf_left := by
    rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
    have hinf : PointedCone.map (e : V →ₗ[ℝ] E) (σ ⊓ τ) =
        PointedCone.map (e : V →ₗ[ℝ] E) σ ⊓ PointedCone.map (e : V →ₗ[ℝ] E) τ := by
      ext y; simp only [Submodule.mem_inf, PointedCone.mem_map]
      refine ⟨fun ⟨x, ⟨hxσ, hxτ⟩, hy⟩ ↦ ⟨⟨x, hxσ, hy⟩, ⟨x, hxτ, hy⟩⟩, ?_⟩
      rintro ⟨⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩
      obtain rfl := e.injective (hy₁.trans hy₂.symm); exact ⟨x₁, ⟨hx₁, hx₂⟩, hy₁⟩
    rw [← hinf]; exact (Φ.inf_isFaceOf_left hσ hτ).map_equiv e

private noncomputable def fanEuclideanEquiv (Φ : Fan i) :
    V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℤ N)) := by
  let _ := Φ.lattice.free; let _ := Φ.lattice.finite
  exact (Φ.lattice.isBaseChange.basis (Module.finBasis ℤ N)).equivFun.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℤ N)) ℝ).symm.toLinearEquiv

/-- On a complete fan `Φ`, every maximal cone spans `V` over `ℝ`. -/
theorem isComplete_span_eq_top_of_maximal {Φ : Fan i} (hΦ : Φ.IsComplete)
    {σ : PointedCone ℝ V} (hσ : Maximal (· ∈ Φ.cones) σ) :
    Submodule.span ℝ (σ : Set V) = ⊤ := by
  classical
  let e := fanEuclideanEquiv Φ
  let Δ := toPolyhedralFanAlong Φ e
  let σE := PointedCone.map e.toLinearMap σ
  obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior σE.convex ⟨0, σE.zero_mem⟩
  let others : Set (PointedCone ℝ V) := {τ | τ ∈ Φ.cones ∧ τ ≠ σ}
  let C : Set (EuclideanSpace ℝ (Fin (Module.finrank ℤ N))) :=
    ⋃ τ ∈ others, SetLike.coe (PointedCone.map e.toLinearMap τ)
  have hothers_fin : others.Finite := Φ.finite_cones.subset fun _ h ↦ h.1
  have hC_closed : IsClosed C := hothers_fin.isClosed_biUnion fun τ hτ ↦
    PointedCone.FG.isClosed (Δ.isFG ⟨τ, hτ.1, rfl⟩)
  have hx₀_C : x₀ ∉ C := by
    simp only [C, others, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and]
    rintro τ ⟨hτ1, hτ2⟩ hxτ
    have heq := (Δ.inf_isFaceOf_left ⟨σ, hσ.prop, rfl⟩ ⟨τ, hτ1, rfl⟩).eq_of_mem_intrinsicInterior
      hx₀ ⟨intrinsicInterior_subset hx₀, hxτ⟩
    have hle : σ ≤ τ := fun v hv ↦ by
      obtain ⟨w, hw, hwe⟩ := inf_eq_left.mp heq ⟨v, hv, rfl⟩; exact e.injective hwe ▸ hw
    exact hτ2 (hσ.eq_of_ge hτ1 hle)
  have hcompl_sub : Cᶜ ⊆ (σE : Set _) := fun y hy ↦ by
    obtain ⟨τ, hτ, hyτ⟩ := (Fan.isComplete_iff Φ).mp hΦ (e.symm y)
    by_cases hτσ : τ = σ
    · subst hτσ; exact ⟨e.symm y, hyτ, e.apply_symm_apply y⟩
    · exact (hy (Set.mem_biUnion (show τ ∈ others from ⟨hτ, hτσ⟩)
        ⟨e.symm y, hyτ, e.apply_symm_apply y⟩)).elim
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hC_closed.isOpen_compl x₀ hx₀_C
  rw [eq_top_iff]; intro v _
  by_cases hv : e v = 0
  · rw [e.map_eq_zero_iff.mp hv]; exact Submodule.zero_mem _
  · have hnorm_pos : 0 < ‖e v‖ := norm_pos_iff.mpr hv
    let t : ℝ := r / (2 * ‖e v‖)
    have ht_pos : 0 < t := by positivity
    have h1 : x₀ + t • e v ∈ σE := hcompl_sub <| hr_ball <| by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      calc t * ‖e v‖ = r / 2 := by dsimp [t]; field_simp [hnorm_pos.ne']
        _ < r := half_lt_self hr_pos
    obtain ⟨v₁, hv₁, hv₁e⟩ := PointedCone.mem_map.mp h1
    obtain ⟨v₀, hv₀, hv₀e⟩ := PointedCone.mem_map.mp (intrinsicInterior_subset hx₀)
    have hv_eq : v = t⁻¹ • (v₁ - v₀) := e.injective <| by
      change e v = e (t⁻¹ • (v₁ - v₀))
      rw [map_smul, map_sub]
      have hv₁e' : e v₁ = x₀ + t • e v := hv₁e
      have hv₀e' : e v₀ = x₀ := hv₀e
      rw [hv₁e', hv₀e', add_sub_cancel_left, inv_smul_smul₀ ht_pos.ne']
    rw [hv_eq]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.subset_span hv₁) (Submodule.subset_span hv₀))

theorem exists_cone_span_eq_top_of_isComplete {Φ : Fan i} (hΦ : Φ.IsComplete) :
    ∃ σ ∈ Φ.cones, Submodule.span ℝ (σ : Set V) = ⊤ := by
  obtain ⟨⟨τ, hτ⟩⟩ := hΦ.nonempty_cones
  obtain ⟨σ, -, hσmax⟩ := Φ.finite_cones.exists_le_maximal hτ
  exact ⟨σ, hσmax.prop, isComplete_span_eq_top_of_maximal hΦ hσmax⟩

/-- On a complete fan `Φ`, every cone `τ ∈ Φ.cones` equals the intersection of the maximal cones of
`Φ` containing `τ`. -/
theorem isComplete_biInter_maximal_eq {Φ : Fan i} (hΦ : Φ.IsComplete) {τ : PointedCone ℝ V}
    (hτ : τ ∈ Φ.cones) :
    (⋂ σ ∈ {σ : PointedCone ℝ V | Maximal (· ∈ Φ.cones) σ ∧ τ ≤ σ}, (σ : Set V)) =
      (τ : Set V) := by
  classical
  refine Set.Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, and_imp]; exact fun σ _ hle ↦ hle hz
  let e := fanEuclideanEquiv Φ
  let Δ := toPolyhedralFanAlong Φ e
  let τE := PointedCone.map e.toLinearMap τ
  obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior τE.convex ⟨0, τE.zero_mem⟩
  let u : ℕ → _ := fun n ↦ x₀ - ((n : ℝ) + 1)⁻¹ • e z
  have hcov (n : ℕ) : ∃ σ : Φ.cones, Maximal (· ∈ Φ.cones) σ.1 ∧ e.symm (u n) ∈ σ.1 := by
    obtain ⟨ω, hω, huω⟩ := (Fan.isComplete_iff Φ).mp hΦ (e.symm (u n))
    obtain ⟨σ, hωσ, hσmax⟩ := Φ.finite_cones.exists_le_maximal hω
    exact ⟨⟨σ, hσmax.prop⟩, hσmax, hωσ huω⟩
  choose S hSmax hSu using hcov
  obtain ⟨σ₀, hinf⟩ := Finite.exists_infinite_fiber S
  let σ₀E := PointedCone.map e.toLinearMap σ₀.1
  have hu_mem : ∀ n ∈ S ⁻¹' {σ₀}, u n ∈ (σ₀E : Set _) := fun n hn ↦ by
    have hn' : S n = σ₀ := by simpa using hn
    exact ⟨e.symm (u n), hn' ▸ hSu n, e.apply_symm_apply (u n)⟩
  have hlim : Filter.Tendsto u Filter.atTop (nhds x₀) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa [u] using tendsto_const_nhds.sub (hinv.smul_const (e z))
  have hinfS : (S ⁻¹' {σ₀}).Infinite := Set.infinite_coe_iff.mp hinf
  have hx₀_cl : x₀ ∈ closure (σ₀E : Set _) := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
    obtain ⟨n, hnS, hnN⟩ := hinfS.exists_gt N₀
    exact ⟨u n, hu_mem n hnS, by rw [dist_comm]; exact hN₀ n hnN.le⟩
  have hx₀_σ₀ : x₀ ∈ σ₀E :=
    (PointedCone.FG.isClosed (Δ.isFG ⟨σ₀.1, σ₀.2, rfl⟩)).closure_subset hx₀_cl
  have hτ_le_σ₀E : τE ≤ σ₀E := inf_eq_left.mp <|
    (Δ.inf_isFaceOf_left ⟨τ, hτ, rfl⟩ ⟨σ₀.1, σ₀.2, rfl⟩).eq_of_mem_intrinsicInterior hx₀
      ⟨intrinsicInterior_subset hx₀, hx₀_σ₀⟩
  have hτ_le_σ₀ : τ ≤ σ₀.1 := fun v hv ↦ by
    obtain ⟨w, hw, hwe⟩ := hτ_le_σ₀E ⟨v, hv, rfl⟩; exact e.injective hwe ▸ hw
  obtain ⟨n₀, hn₀⟩ := hinfS.nonempty
  have hn₀' : S n₀ = σ₀ := by simpa using hn₀
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, and_imp] at hz
  have hz_σ₀E : e z ∈ σ₀E := ⟨z, hz σ₀.1 (hn₀' ▸ hSmax n₀) hτ_le_σ₀, rfl⟩
  have hsum : ((n₀ : ℝ) + 1)⁻¹ • e z + u n₀ = x₀ := by simp [u]
  obtain ⟨w, hw, hwe⟩ := (Δ.isFaceOf_of_le ⟨σ₀.1, σ₀.2, rfl⟩ ⟨τ, hτ, rfl⟩
    hτ_le_σ₀E).mem_of_smul_add_mem hz_σ₀E (hu_mem n₀ hn₀) (by positivity)
    (hsum ▸ intrinsicInterior_subset hx₀)
  exact e.injective hwe ▸ hw

/-! #### Theorem 4.2: Numerical Criterion for Cartier and Ample Divisors -/

/-- **Cartier criterion on maximal cones**: `D : Φ.Ray →₀ ℤ` is Cartier iff on every maximal cone
`σ` of `Φ` there is `m : N →+ ℤ` with `m(u_ρ) = -D(ρ)` for all rays `ρ` of `σ`. -/
theorem mem_range_divisorOfSupportFunction_iff_maximal (Φ : Fan i) (D : Φ.Ray →₀ ℤ) :
    D ∈ Φ.divisorOfSupportFunction.range ↔
      ∀ σ : PointedCone ℝ V, Maximal (· ∈ Φ.cones) σ →
        ∃ m : N →+ ℤ, ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ → m (Φ.rayGenerator ρ) = -D ρ := by
  rw [Φ.mem_range_divisorOfSupportFunction_iff]
  refine ⟨fun h σ hσ ↦ h σ hσ.prop, fun h τ hτ ↦ ?_⟩
  obtain ⟨σ, hτσ, hσmax⟩ := Φ.finite_cones.exists_le_maximal hτ
  obtain ⟨m, hm⟩ := h σ hσmax
  exact ⟨m, fun ρ hρ ↦ hm ρ (Subtype.coe_le_coe.mpr hρ |>.trans hτσ)⟩

/-- **Uniqueness modulo `σ^⊥ ∩ M`**: `m₁, m₂ : N →+ ℤ` agree on all primitive ray generators of
`σ ∈ Φ.cones` iff `m₁ - m₂ ∈ conePerpSubgroup Φ.lattice σ`. -/
theorem rayGenerator_eq_iff_sub_mem_conePerpSubgroup {Φ : Fan i} {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (m₁ m₂ : N →+ ℤ) :
    (∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ → m₁ (Φ.rayGenerator ρ) = m₂ (Φ.rayGenerator ρ)) ↔
      m₁ - m₂ ∈ conePerpSubgroup Φ.lattice σ := by
  rw [mem_conePerpSubgroup_iff]
  refine ⟨fun h x hx ↦ ?_, fun h ρ hρ ↦ ?_⟩
  · have hhull : PointedCone.hull ℝ
        ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩}) = σ :=
      Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩
    refine Submodule.span_induction (p := fun y _ ↦ Φ.lattice.realCharacter (m₁ - m₂) y = 0)
      (by rintro _ ⟨ρ, hρ, rfl⟩; simp [Function.comp_apply, map_sub, h ρ hρ])
      (map_zero _) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero])
      (PointedCone.hull_le_span ℝ _ (hhull.symm ▸ hx))
  · have h0 := h (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem_of_le (σ := ⟨σ, hσ⟩) hρ)
    simp only [map_sub, LinearMap.sub_apply, Φ.lattice.realCharacter_apply, sub_eq_zero] at h0
    exact_mod_cast h0

theorem eq_of_rayGenerator_eq_of_span_eq_top {Φ : Fan i} {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) {m₁ m₂ : N →+ ℤ}
    (h : ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ → m₁ (Φ.rayGenerator ρ) = m₂ (Φ.rayGenerator ρ)) :
    m₁ = m₂ := by
  have hmem := (rayGenerator_eq_iff_sub_mem_conePerpSubgroup hσ m₁ m₂).mp h
  rwa [conePerpSubgroup_eq_bot_of_span_eq_top Φ.lattice hspan, AddSubgroup.mem_bot,
    sub_eq_zero] at hmem

/-- Unique local character homomorphism `ψ ↦ m_σ` on a full-dimensional cone `σ ∈ Φ.cones`. -/
noncomputable def coneCharacterHom (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) : Φ.SupportFunction →+ (N →+ ℤ) where
  toFun ψ := (ψ.exists_character σ hσ).choose
  map_zero' := eq_of_rayGenerator_eq_of_span_eq_top hσ hspan fun ρ hρ ↦ by
    have h : (0 : Φ.SupportFunction) ⟨i (Φ.rayGenerator ρ), _⟩ = _ :=
      (Fan.SupportFunction.exists_character (0 : Φ.SupportFunction) σ hσ).choose_spec
        (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem_of_le (σ := ⟨σ, hσ⟩) hρ)
    simp only [Fan.SupportFunction.zero_apply, Φ.lattice.realCharacter_apply] at h
    exact_mod_cast h.symm
  map_add' ψ₁ ψ₂ := eq_of_rayGenerator_eq_of_span_eq_top hσ hspan fun ρ hρ ↦ by
    have hx := Φ.rayGenerator_mem_of_le (σ := ⟨σ, hσ⟩) hρ
    have h₁₂ : (ψ₁ + ψ₂) ⟨i (Φ.rayGenerator ρ), _⟩ = _ :=
      ((ψ₁ + ψ₂).exists_character σ hσ).choose_spec (i (Φ.rayGenerator ρ)) hx
    have h₁ : ψ₁ ⟨i (Φ.rayGenerator ρ), _⟩ = _ :=
      (ψ₁.exists_character σ hσ).choose_spec (i (Φ.rayGenerator ρ)) hx
    have h₂ : ψ₂ ⟨i (Φ.rayGenerator ρ), _⟩ = _ :=
      (ψ₂.exists_character σ hσ).choose_spec (i (Φ.rayGenerator ρ)) hx
    simp only [Fan.SupportFunction.add_apply, Φ.lattice.realCharacter_apply] at h₁₂ h₁ h₂
    exact_mod_cast (by push_cast; linarith :
      (((ψ₁ + ψ₂).exists_character σ hσ).choose (Φ.rayGenerator ρ) : ℝ) =
        (((ψ₁.exists_character σ hσ).choose (Φ.rayGenerator ρ) +
          (ψ₂.exists_character σ hσ).choose (Φ.rayGenerator ρ) : ℤ) : ℝ))

theorem coneCharacterHom_apply_mem (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) (ψ : Φ.SupportFunction) (x : V) (hx : x ∈ σ) :
    ψ ⟨x, Φ.subset_support hσ hx⟩ =
      Φ.lattice.realCharacter (coneCharacterHom Φ hσ hspan ψ) x :=
  (ψ.exists_character σ hσ).choose_spec x hx

@[simp, grind =]
theorem coneCharacterHom_rayGenerator (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) (ψ : Φ.SupportFunction) {ρ : Φ.Ray}
    (hρ : ρ.toCone.1 ≤ σ) :
    coneCharacterHom Φ hσ hspan ψ (Φ.rayGenerator ρ) = -Φ.divisorOfSupportFunction ψ ρ := by
  have := Φ.divisorOfSupportFunction_apply_of_eq_realCharacter (σ := ⟨σ, hσ⟩)
    (coneCharacterHom_apply_mem Φ hσ hspan ψ) hρ
  omega

@[simp, grind =]
theorem coneCharacterHom_ofCharacter (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) (m : N →+ ℤ) :
    coneCharacterHom Φ hσ hspan (Φ.ofCharacter m) = -m :=
  eq_of_rayGenerator_eq_of_span_eq_top hσ hspan fun ρ hρ ↦ by
    rw [coneCharacterHom_rayGenerator Φ hσ hspan _ hρ, Φ.divisorOfSupportFunction_ofCharacter,
      Φ.principalDivisorHom_apply, AddMonoidHom.neg_apply]

/-- Integral upper-convexity slack functional `[ψ] ↦ m_σ(u_ρ) + D_ψ(ρ)` on `Φ.ToricPicardGroup`. -/
noncomputable def wallFunctionalInt (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) (ρ : Φ.Ray) : Φ.ToricPicardGroup →+ ℤ :=
  QuotientAddGroup.lift Φ.ofCharacterHom.range
    { toFun := fun ψ ↦ coneCharacterHom Φ hσ hspan ψ (Φ.rayGenerator ρ) +
        Φ.divisorOfSupportFunction ψ ρ
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp; ring }
    (by rintro _ ⟨m, rfl⟩; simp)

@[simp, grind =]
theorem wallFunctionalInt_toToricPicardGroup (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) (ρ : Φ.Ray) (ψ : Φ.SupportFunction) :
    wallFunctionalInt Φ hσ hspan ρ (Φ.toToricPicardGroup ψ) =
      coneCharacterHom Φ hσ hspan ψ (Φ.rayGenerator ρ) + Φ.divisorOfSupportFunction ψ ρ := by
  rw [Φ.toToricPicardGroup_def]; rfl

@[simp]
theorem wallFunctionalInt_eq_zero_of_le (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) {ρ : Φ.Ray} (hρ : ρ.toCone.1 ≤ σ) :
    wallFunctionalInt Φ hσ hspan ρ = 0 :=
  AddMonoidHom.ext fun p ↦ by
    obtain ⟨ψ, hψ⟩ := Φ.toToricPicardGroup_surjective p
    rw [← hψ, wallFunctionalInt_toToricPicardGroup, coneCharacterHom_rayGenerator Φ hσ hspan ψ hρ]
    simp

private theorem supportFunction_cone_ray_ineq {Φ : Fan i} (ψ : Φ.SupportFunction) {m : N →+ ℤ}
    (hle_all : ∀ ρ : Φ.Ray, -Φ.divisorOfSupportFunction ψ ρ ≤ m (Φ.rayGenerator ρ))
    (y : Φ.support) : ψ y ≤ Φ.lattice.realCharacter m y.1 := by
  obtain ⟨τ, hτ, hyτ⟩ := Φ.mem_support.mp y.2
  obtain ⟨m_τ, hm_τ⟩ := ψ.exists_character τ hτ
  have hy_eq : ψ y = Φ.lattice.realCharacter m_τ y.1 := hm_τ y.1 hyτ
  rw [hy_eq]
  suffices h0 : 0 ≤ (Φ.lattice.realCharacter m - Φ.lattice.realCharacter m_τ) y.1 by
    simpa [LinearMap.sub_apply, sub_nonneg] using h0
  have hhull : PointedCone.hull ℝ
      ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨τ, hτ⟩}) = τ :=
    Φ.hull_rayGenerator_eq_cone ⟨τ, hτ⟩
  refine Submodule.span_induction (R := Nonneg ℝ)
    (p := fun w _ ↦ 0 ≤ (Φ.lattice.realCharacter m - Φ.lattice.realCharacter m_τ) w)
    ?_ (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_nonneg ha hb)
    (fun r _ _ ha ↦ by rw [LinearMap.map_smul_of_tower]; exact mul_nonneg r.2 ha)
    (hhull.symm ▸ hyτ)
  rintro _ ⟨ρ, hρ, rfl⟩
  simp only [Function.comp_apply, LinearMap.sub_apply, Φ.lattice.realCharacter_apply, sub_nonneg]
  have h1 := Φ.divisorOfSupportFunction_apply_of_eq_realCharacter (σ := ⟨τ, hτ⟩)
    (fun x hx ↦ hm_τ x hx) hρ
  have h2 := hle_all ρ
  exact_mod_cast (by omega : m_τ (Φ.rayGenerator ρ) ≤ m (Φ.rayGenerator ρ))

private theorem supportFunction_cone_ray_strict {Φ : Fan i} (ψ : Φ.SupportFunction)
    {σ : PointedCone ℝ V} {m : N →+ ℤ}
    (hle_on : ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ →
      m (Φ.rayGenerator ρ) = -Φ.divisorOfSupportFunction ψ ρ)
    (hlt_off : ∀ ρ : Φ.Ray, ¬ ρ.toCone.1 ≤ σ →
      -Φ.divisorOfSupportFunction ψ ρ < m (Φ.rayGenerator ρ))
    (y : Φ.support) (hy : y.1 ∉ σ) : ψ y < Φ.lattice.realCharacter m y.1 := by
  classical
  have hle_all (ρ : Φ.Ray) : -Φ.divisorOfSupportFunction ψ ρ ≤ m (Φ.rayGenerator ρ) :=
    if h : ρ.toCone.1 ≤ σ then (hle_on ρ h).symm.le else (hlt_off ρ h).le
  obtain ⟨τ, hτ, hyτ⟩ := Φ.mem_support.mp y.2
  obtain ⟨m_τ, hm_τ⟩ := ψ.exists_character τ hτ
  let S : Set Φ.Ray := {ρ : Φ.Ray | ρ.toCone ≤ ⟨τ, hτ⟩}
  let _ := Fintype.ofFinite S
  have hhull : PointedCone.hull ℝ ((i ∘ Φ.rayGenerator) '' S) = τ :=
    Φ.hull_rayGenerator_eq_cone ⟨τ, hτ⟩
  have hy_hull : y.1 ∈ PointedCone.hull ℝ (Set.range fun ρ : S ↦ i (Φ.rayGenerator ρ.1)) := by
    rw [show Set.range (fun ρ : S ↦ i (Φ.rayGenerator ρ.1)) = (i ∘ Φ.rayGenerator) '' S by
      ext; simp [S]]
    exact hhull.symm ▸ hyτ
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hy_hull
  obtain ⟨ρ₀, hc₀, hρ₀_not⟩ : ∃ ρ : S, (0 : ℝ) < (c ρ : ℝ) ∧ ¬ ρ.1.toCone.1 ≤ σ := by
    by_contra hall; push Not at hall; apply hy; rw [← hc]
    refine σ.sum_mem fun ρ _ ↦ ?_
    rcases eq_or_lt_of_le (c ρ).2 with h0 | hpos
    · have hc0 : c ρ = 0 := Subtype.ext h0.symm; simp [hc0]
    · exact PointedCone.smul_mem σ hpos.le (hall ρ hpos (Φ.rayGenerator_mem ρ))
  have hm_eq (ρ : S) : m_τ (Φ.rayGenerator ρ.1) = -Φ.divisorOfSupportFunction ψ ρ.1 := by
    have := Φ.divisorOfSupportFunction_apply_of_eq_realCharacter (σ := ⟨τ, hτ⟩)
      (fun x hx ↦ hm_τ x hx) ρ.2
    omega
  have hy_eq : ψ y = Φ.lattice.realCharacter m_τ y.1 := hm_τ y.1 hyτ
  rw [hy_eq, ← hc, map_sum, map_sum]
  refine Finset.sum_lt_sum (fun ρ _ ↦ ?_) ⟨ρ₀, Finset.mem_univ ρ₀, ?_⟩
  · rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Φ.lattice.realCharacter_apply,
      Φ.lattice.realCharacter_apply, ← Nonneg.coe_smul, ← Nonneg.coe_smul, smul_eq_mul, smul_eq_mul,
      hm_eq ρ, Int.cast_neg]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle_all ρ.1) (c ρ).2
  · rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Φ.lattice.realCharacter_apply,
      Φ.lattice.realCharacter_apply, ← Nonneg.coe_smul, ← Nonneg.coe_smul, smul_eq_mul, smul_eq_mul,
      hm_eq ρ₀, Int.cast_neg]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt_off ρ₀.1 hρ₀_not) hc₀

/-- On a complete fan `Φ`, nefness of `[ψ]` is equivalent to nonnegativity of all maximal-cone wall
functionals `wallFunctionalInt`. -/
theorem isNefPicardClass_iff_forall_wallFunctionalInt {Φ : Fan i} (hΦ : Φ.IsComplete)
    (ψ : Φ.SupportFunction) :
    IsNefPicardClass Φ (Φ.toToricPicardGroup ψ) ↔
      ∀ (σ : PointedCone ℝ V) (hσ : Maximal (· ∈ Φ.cones) σ) (ρ : Φ.Ray),
        0 ≤ wallFunctionalInt Φ hσ.prop (isComplete_span_eq_top_of_maximal hΦ hσ) ρ
          (Φ.toToricPicardGroup ψ) := by
  rw [isNefPicardClass_toToricPicardGroup, Fan.SupportFunction.isUpperConvex_iff_forall_maximal]
  refine ⟨fun h σ hσ ρ ↦ ?_, fun h σ hσ ↦ ?_⟩
  · obtain ⟨m, h_eq, h_le⟩ := h σ hσ
    have hm : m = coneCharacterHom Φ hσ.prop (isComplete_span_eq_top_of_maximal hΦ hσ) ψ :=
      eq_of_rayGenerator_eq_of_span_eq_top hσ.prop (isComplete_span_eq_top_of_maximal hΦ hσ)
        fun ν hν ↦ by
          rw [coneCharacterHom_rayGenerator _ _ _ _ hν]
          have := Φ.divisorOfSupportFunction_apply_of_eq_realCharacter (σ := ⟨σ, hσ.prop⟩) h_eq hν
          omega
    rw [wallFunctionalInt_toToricPicardGroup, ← hm]
    have hρ := h_le ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩
    rw [Φ.lattice.realCharacter_apply] at hρ
    exact_mod_cast (by push_cast; linarith [Φ.cast_divisorOfSupportFunction_apply ψ ρ] :
      (0 : ℝ) ≤ (m (Φ.rayGenerator ρ) + Φ.divisorOfSupportFunction ψ ρ : ℤ))
  · let hspan := isComplete_span_eq_top_of_maximal hΦ hσ
    refine ⟨coneCharacterHom Φ hσ.prop hspan ψ, coneCharacterHom_apply_mem Φ hσ.prop hspan ψ,
      supportFunction_cone_ray_ineq ψ fun ρ ↦ ?_⟩
    have h0 := h σ hσ ρ; rw [wallFunctionalInt_toToricPicardGroup] at h0; omega

/-- Ampleness equivalences on a complete fan `Φ` between `IsAmplePicardClass`, the maximal-cone
numerical ray criterion, asymptotic strict upper convexity across all cones, and global-section
affine-chart separation. -/
theorem isAmplePicardClass_tfae_of_isComplete {Φ : Fan i} (hΦ : Φ.IsComplete)
    (ψ : Φ.SupportFunction) :
    List.TFAE
      [ IsAmplePicardClass Φ (Φ.toToricPicardGroup ψ),
        ∀ σ : PointedCone ℝ V, Maximal (· ∈ Φ.cones) σ →
          ∀ m : N →+ ℤ, (∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ →
              m (Φ.rayGenerator ρ) = -Φ.divisorOfSupportFunction ψ ρ) →
            ∀ ρ : Φ.Ray, ¬ ρ.toCone.1 ≤ σ →
              -Φ.divisorOfSupportFunction ψ ρ < m (Φ.rayGenerator ρ),
        ∃ k : ℕ, 0 < k ∧ (k • ψ).IsStrictlyUpperConvex,
        ∀ σ ∈ Φ.cones, ∃ k : ℕ, 0 < k ∧ ∃ m : N →+ ℤ,
          Φ.lattice.realCharacter m ∈ Φ.sectionPolytope (k • Φ.divisorOfSupportFunction ψ) ∧
          {y : Φ.support | ((k : ℝ) * ψ y) = Φ.lattice.realCharacter m y.1} =
            {y : Φ.support | y.1 ∈ σ} ] := by
  classical
  tfae_have 1 → 2 := by
    rw [isAmplePicardClass_toToricPicardGroup,
      Fan.SupportFunction.isStrictlyUpperConvexOnMaximal_iff]
    rintro ⟨-, hψ⟩ σ hσ m hm ρ hρ
    obtain ⟨m', h_eq, h_lt⟩ := hψ σ hσ
    have hmm' : m = m' := eq_of_rayGenerator_eq_of_span_eq_top hσ.prop
      (isComplete_span_eq_top_of_maximal hΦ hσ) fun ν hν ↦ by
        rw [hm ν hν]
        have := Φ.divisorOfSupportFunction_apply_of_eq_realCharacter (σ := ⟨σ, hσ.prop⟩) h_eq hν
        omega
    subst hmm'
    have hu_not : i (Φ.rayGenerator ρ) ∉ σ := fun hmem ↦ hρ <| by
      rw [Φ.toCone_eq_hull_rayGenerator ρ, Submodule.span_le, Set.singleton_subset_iff]; exact hmem
    have hstrict := h_lt ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ hu_not
    rw [Φ.lattice.realCharacter_apply] at hstrict
    exact_mod_cast (by linarith [Φ.cast_divisorOfSupportFunction_apply ψ ρ] :
      (-(Φ.divisorOfSupportFunction ψ ρ) : ℝ) < (m (Φ.rayGenerator ρ) : ℝ))
  tfae_have 2 → 3 := by
    intro hray
    have hψ_max : ∀ (σ : PointedCone ℝ V) (hσ : Maximal (· ∈ Φ.cones) σ), ∃ m : N →+ ℤ,
        (∀ (x : V) (hx : x ∈ σ),
          ψ ⟨x, Φ.subset_support hσ.prop hx⟩ = Φ.lattice.realCharacter m x) ∧
          ∀ y : Φ.support, y.1 ∉ σ → ψ y < Φ.lattice.realCharacter m y.1 := fun σ hσ ↦ by
      let hspan := isComplete_span_eq_top_of_maximal hΦ hσ
      let m_σ := coneCharacterHom Φ hσ.prop hspan ψ
      have hm_on (ρ : Φ.Ray) (hρ : ρ.toCone.1 ≤ σ) :=
        coneCharacterHom_rayGenerator Φ hσ.prop hspan ψ hρ
      exact ⟨m_σ, coneCharacterHom_apply_mem Φ hσ.prop hspan ψ,
        supportFunction_cone_ray_strict ψ hm_on (hray σ hσ m_σ hm_on)⟩
    let _ := Fintype.ofFinite Φ.cones
    let M : Φ.cones → Finset Φ.cones := fun τ ↦
      Finset.univ.filter fun σ : Φ.cones ↦ Maximal (· ∈ Φ.cones) σ.1 ∧ τ.1 ≤ σ.1
    have hM_pos (τ : Φ.cones) : 0 < (M τ).card := by
      obtain ⟨σ, hτσ, hσmax⟩ := Φ.finite_cones.exists_le_maximal τ.2
      exact Finset.card_pos.mpr
        ⟨⟨σ, hσmax.prop⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσmax, hτσ⟩⟩
    refine ⟨∏ τ : Φ.cones, (M τ).card, Finset.prod_pos fun τ _ ↦ hM_pos τ,
      Fan.SupportFunction.isStrictlyUpperConvex_iff.mpr fun τ hτ ↦ ?_⟩
    let τc : Φ.cones := ⟨τ, hτ⟩
    let q : ℕ := ∏ ω ∈ Finset.univ.erase τc, (M ω).card
    have hq_pos : 0 < q := Finset.prod_pos fun ω _ ↦ hM_pos ω
    have hK_eq : (∏ ω : Φ.cones, (M ω).card) = q * (M τc).card := by
      rw [mul_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τc)]
    choose m_max hm_eq hm_lt using
      fun (σ : Φ.cones) (hσ : Maximal (· ∈ Φ.cones) σ.1) ↦ hψ_max σ.1 hσ
    let m_sum : N →+ ℤ := ∑ σ ∈ (M τc).attach, m_max σ.1 (Finset.mem_filter.mp σ.2).2.1
    refine ⟨q • m_sum, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · simp only [Fan.SupportFunction.nsmul_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul,
        hK_eq, Nat.cast_mul, mul_assoc]
      congr 1
      have hsum : ∀ σ ∈ (M τc).attach,
          Φ.lattice.realCharacter (m_max σ.1 (Finset.mem_filter.mp σ.2).2.1) x =
            ψ ⟨x, Φ.subset_support hτ hx⟩ := fun σ _ ↦
        (hm_eq σ.1 (Finset.mem_filter.mp σ.2).2.1 x ((Finset.mem_filter.mp σ.2).2.2 hx)).symm
      simp only [m_sum, map_sum, LinearMap.sum_apply]
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    · have hnot_inter : y.1 ∉ ⋂ σ ∈ {σ : PointedCone ℝ V | Maximal (· ∈ Φ.cones) σ ∧ τ ≤ σ},
          (σ : Set V) := by rwa [isComplete_biInter_maximal_eq hΦ hτ]
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_forall, exists_prop] at hnot_inter
      obtain ⟨σ₀, ⟨hσ₀_max, hτ_σ₀⟩, hy_not_σ₀⟩ := hnot_inter
      let σ₀c : {x // x ∈ M τc} :=
        ⟨⟨σ₀, hσ₀_max.prop⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀_max, hτ_σ₀⟩⟩
      simp only [Fan.SupportFunction.nsmul_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul,
        hK_eq, Nat.cast_mul, mul_assoc]
      refine mul_lt_mul_of_pos_left ?_ (Nat.cast_pos.mpr hq_pos)
      have hlt_sum : ∑ _σ ∈ (M τc).attach, ψ y < ∑ σ ∈ (M τc).attach,
          Φ.lattice.realCharacter (m_max σ.1 (Finset.mem_filter.mp σ.2).2.1) y.1 :=
        Finset.sum_lt_sum (fun σ _ ↦ if hyσ : y.1 ∈ σ.1.1 then
            (hm_eq σ.1 (Finset.mem_filter.mp σ.2).2.1 y.1 hyσ).le
          else (hm_lt σ.1 (Finset.mem_filter.mp σ.2).2.1 y hyσ).le)
          ⟨σ₀c, Finset.mem_attach _ _, hm_lt σ₀c.1 hσ₀_max y hy_not_σ₀⟩
      simpa [m_sum, map_sum, LinearMap.sum_apply, Finset.sum_const, Finset.card_attach,
        nsmul_eq_mul] using hlt_sum
  tfae_have 3 → 4 := by
    rintro ⟨k, hk, hkψ⟩ σ hσ
    obtain ⟨m, h_eq, h_lt⟩ := Fan.SupportFunction.isStrictlyUpperConvex_iff.mp hkψ σ hσ
    refine ⟨k, hk, m, ?_, ?_⟩
    · rw [← map_nsmul, Φ.sectionPolytope_divisorOfSupportFunction_eq]
      exact fun y ↦ if hy : y.1 ∈ σ then (h_eq y.1 hy).le else (h_lt y hy).le
    · simpa [Fan.SupportFunction.nsmul_apply, nsmul_eq_mul] using
        Fan.SupportFunction.setOf_eq_realCharacter_eq_of_strict hσ h_eq h_lt
  tfae_have 4 → 1 := by
    rw [isAmplePicardClass_toToricPicardGroup,
      Fan.SupportFunction.isStrictlyUpperConvexOnMaximal_iff]
    intro hsep
    have hmax : ∀ (σ : PointedCone ℝ V) (hσ : Maximal (· ∈ Φ.cones) σ), ∃ m : N →+ ℤ,
        (∀ (x : V) (hx : x ∈ σ),
          ψ ⟨x, Φ.subset_support hσ.prop hx⟩ = Φ.lattice.realCharacter m x) ∧
          ∀ y : Φ.support, y.1 ∉ σ → ψ y < Φ.lattice.realCharacter m y.1 := fun σ hσ ↦ by
      obtain ⟨k, hk, m, hm_poly, hm_set⟩ := hsep σ hσ.prop
      rw [← map_nsmul, Φ.sectionPolytope_divisorOfSupportFunction_eq] at hm_poly
      have hspan := isComplete_span_eq_top_of_maximal hΦ hσ
      let m_σ := coneCharacterHom Φ hσ.prop hspan ψ
      have hm_eq_k : m = k • m_σ := eq_of_rayGenerator_eq_of_span_eq_top hσ.prop hspan fun ρ hρ ↦ by
        have hx : (⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ : Φ.support) ∈
            {y : Φ.support | y.1 ∈ σ} := Φ.rayGenerator_mem_of_le (σ := ⟨σ, hσ.prop⟩) hρ
        rw [← hm_set] at hx; dsimp only [Set.mem_ofPred_eq] at hx
        rw [Φ.lattice.realCharacter_apply] at hx
        have hcast := Φ.cast_divisorOfSupportFunction_apply ψ ρ
        rw [AddMonoidHom.nsmul_apply, coneCharacterHom_rayGenerator Φ hσ.prop hspan ψ hρ,
          nsmul_eq_mul]
        exact_mod_cast (by nlinarith :
          (m (Φ.rayGenerator ρ) : ℝ) = (k : ℝ) * (-((Φ.divisorOfSupportFunction ψ ρ : ℤ) : ℝ)))
      refine ⟨m_σ, coneCharacterHom_apply_mem Φ hσ.prop hspan ψ, fun y hy ↦ ?_⟩
      have hle := hm_poly y
      simp only [Fan.SupportFunction.nsmul_apply, nsmul_eq_mul] at hle
      have hlt : (k : ℝ) * ψ y < Φ.lattice.realCharacter m y.1 :=
        lt_of_le_of_ne hle fun heq ↦ hy ((Set.ext_iff.mp hm_set y).mp heq)
      rw [hm_eq_k, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at hlt
      exact lt_of_mul_lt_mul_left hlt (Nat.cast_pos.mpr hk).le
    refine ⟨(Fan.SupportFunction.isUpperConvex_iff_forall_maximal ψ).mpr fun σ hσ ↦ ?_, hmax⟩
    obtain ⟨m, h_eq, h_lt⟩ := hmax σ hσ
    exact ⟨m, h_eq, fun y ↦ if hy : y.1 ∈ σ then (h_eq y.1 hy).le else (h_lt y hy).le⟩
  tfae_finish

/-- Maximal-cone ray inequality criterion for `IsAmplePicardClass` on a complete fan `Φ`. -/
theorem isAmplePicardClass_iff_forall_maximal_of_isComplete {Φ : Fan i} (hΦ : Φ.IsComplete)
    (ψ : Φ.SupportFunction) :
    IsAmplePicardClass Φ (Φ.toToricPicardGroup ψ) ↔
      ∀ σ : PointedCone ℝ V, Maximal (· ∈ Φ.cones) σ →
        ∀ m : N →+ ℤ, (∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ →
            m (Φ.rayGenerator ρ) = -Φ.divisorOfSupportFunction ψ ρ) →
          ∀ ρ : Φ.Ray, ¬ ρ.toCone.1 ≤ σ →
            -Φ.divisorOfSupportFunction ψ ρ < m (Φ.rayGenerator ρ) :=
  (isAmplePicardClass_tfae_of_isComplete hΦ ψ).out 1 2

/-- Numerical ampleness criterion for Cartier divisors on a complete fan `Φ`. -/
theorem isAmpleCartierDivisor_iff_forall_maximal_of_isComplete {Φ : Fan i} (hΦ : Φ.IsComplete)
    {D : Φ.Ray →₀ ℤ} (hD : D ∈ Φ.divisorOfSupportFunction.range) :
    IsAmpleCartierDivisor Φ D ↔
      ∀ σ : PointedCone ℝ V, Maximal (· ∈ Φ.cones) σ →
        ∀ m : N →+ ℤ, (∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ → m (Φ.rayGenerator ρ) = -D ρ) →
          ∀ ρ : Φ.Ray, ¬ ρ.toCone.1 ≤ σ → -D ρ < m (Φ.rayGenerator ρ) := by
  obtain ⟨ψ, rfl⟩ := hD
  rw [isAmpleCartierDivisor_divisorOfSupportFunction, ← isAmplePicardClass_toToricPicardGroup]
  exact isAmplePicardClass_iff_forall_maximal_of_isComplete hΦ ψ

/-! #### Picard Sublattice and Freeness of `Pic(X_Φ)` -/

/-- Subgroup of torus-invariant Cartier divisors vanishing on all rays of a fixed cone `σ₀`. -/
noncomputable def picardConeZeroSubgroup (Φ : Fan i) (σ₀ : PointedCone ℝ V) :
    AddSubgroup (Φ.Ray →₀ ℤ) where
  carrier := {D : Φ.Ray →₀ ℤ | D ∈ Φ.divisorOfSupportFunction.range ∧
    ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ₀ → D ρ = 0}
  zero_mem' := ⟨Φ.divisorOfSupportFunction.range.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' h₁ h₂ := ⟨AddSubgroup.add_mem _ h₁.1 h₂.1, fun ρ hρ ↦ by simp [h₁.2 ρ hρ, h₂.2 ρ hρ]⟩
  neg_mem' h := ⟨AddSubgroup.neg_mem _ h.1, fun ρ hρ ↦ by simp [h.2 ρ hρ]⟩

/-- Membership criterion for `picardConeZeroSubgroup Φ σ₀`. -/
@[simp, grind =]
theorem mem_picardConeZeroSubgroup_iff (Φ : Fan i) (σ₀ : PointedCone ℝ V) (D : Φ.Ray →₀ ℤ) :
    D ∈ picardConeZeroSubgroup Φ σ₀ ↔
      D ∈ Φ.divisorOfSupportFunction.range ∧ ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ₀ → D ρ = 0 := by rfl

private noncomputable def picardConeZeroToPicardHom (Φ : Fan i) (σ₀ : PointedCone ℝ V) :
    picardConeZeroSubgroup Φ σ₀ →+ Φ.ToricPicardGroup where
  toFun D := cartierRangeToPicardHom Φ ⟨D.1, ((mem_picardConeZeroSubgroup_iff Φ σ₀ D.1).mp D.2).1⟩
  map_zero' := map_zero _
  map_add' D₁ D₂ := by
    have h : (⟨(D₁ + D₂).1, ((mem_picardConeZeroSubgroup_iff Φ σ₀ (D₁ + D₂).1).mp (D₁ + D₂).2).1⟩ :
        Φ.divisorOfSupportFunction.range) =
      ⟨D₁.1, ((mem_picardConeZeroSubgroup_iff Φ σ₀ D₁.1).mp D₁.2).1⟩ +
        ⟨D₂.1, ((mem_picardConeZeroSubgroup_iff Φ σ₀ D₂.1).mp D₂.2).1⟩ := Subtype.ext rfl
    exact congrArg (cartierRangeToPicardHom Φ) h |>.trans (map_add _ _ _)

/-- When `σ₀ ∈ Φ.cones` spans `V`, `cartierRangeToPicardHom Φ` restricts to an additive isomorphism
`picardConeZeroSubgroup Φ σ₀ ≃+ Φ.ToricPicardGroup`. -/
noncomputable def picardSublatticeEquiv {Φ : Fan i} {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    picardConeZeroSubgroup Φ σ₀ ≃+ Φ.ToricPicardGroup :=
  AddEquiv.ofBijective (picardConeZeroToPicardHom Φ σ₀)
    ⟨by
      rintro ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ heq
      obtain ⟨hC₁, h0₁⟩ := (mem_picardConeZeroSubgroup_iff Φ σ₀ D₁).mp hD₁
      obtain ⟨hC₂, h0₂⟩ := (mem_picardConeZeroSubgroup_iff Φ σ₀ D₂).mp hD₂
      apply Subtype.ext
      have hker : (⟨D₁ - D₂, AddSubgroup.sub_mem _ hC₁ hC₂⟩ : Φ.divisorOfSupportFunction.range) ∈
          (cartierRangeToPicardHom Φ).ker := by
        rw [AddMonoidHom.mem_ker]
        have hsub : (⟨D₁ - D₂, AddSubgroup.sub_mem _ hC₁ hC₂⟩ :
            Φ.divisorOfSupportFunction.range) = ⟨D₁, hC₁⟩ - ⟨D₂, hC₂⟩ := rfl
        rw [hsub, map_sub]; exact sub_eq_zero.mpr heq
      obtain ⟨m, hm⟩ := ((exact_principalCartierRangeHom_cartierRangeToPicardHom Φ).1 _).mp hker
      have hm_zero : m = 0 := eq_of_rayGenerator_eq_of_span_eq_top hσ₀ hspan fun ρ hρ ↦ by
        have hval : (principalCartierRangeHom Φ m : Φ.Ray →₀ ℤ) ρ = (D₁ - D₂) ρ :=
          congrArg (fun d : Φ.divisorOfSupportFunction.range ↦ d.1 ρ) hm
        rw [coe_principalCartierRangeHom, Φ.principalDivisorHom_apply, Finsupp.sub_apply,
          h0₁ ρ hρ, h0₂ ρ hρ, sub_self] at hval
        exact hval
      subst hm_zero
      have hval0 : (principalCartierRangeHom Φ 0 : Φ.Ray →₀ ℤ) = D₁ - D₂ :=
        congrArg Subtype.val hm
      rw [map_zero, ZeroMemClass.coe_zero] at hval0
      exact sub_eq_zero.mp hval0.symm,
     fun p ↦ by
      obtain ⟨ψ, hψ⟩ := Φ.toToricPicardGroup_surjective p; rw [← hψ]
      let ψ' := ψ + Φ.ofCharacter (coneCharacterHom Φ hσ₀ hspan ψ)
      refine ⟨⟨Φ.divisorOfSupportFunction ψ',
        (mem_picardConeZeroSubgroup_iff Φ σ₀ _).mpr ⟨⟨ψ', rfl⟩, fun ρ hρ ↦ ?_⟩⟩, ?_⟩
      · simp [ψ', map_add, Φ.divisorOfSupportFunction_ofCharacter,
          coneCharacterHom_rayGenerator Φ hσ₀ hspan ψ hρ]
      · change cartierRangeToPicardHom Φ ⟨Φ.divisorOfSupportFunction ψ', _⟩ = _
        rw [cartierRangeToPicardHom_divisorOfSupportFunction]; simp [ψ']⟩

/-- Evaluation of `picardSublatticeEquiv` on `D : picardConeZeroSubgroup Φ σ₀`. -/
@[simp, grind =]
theorem picardSublatticeEquiv_apply {Φ : Fan i} {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) (D : picardConeZeroSubgroup Φ σ₀) :
    picardSublatticeEquiv hσ₀ hspan D =
      cartierRangeToPicardHom Φ ⟨D.1, ((mem_picardConeZeroSubgroup_iff Φ σ₀ D.1).mp D.2).1⟩ :=
  by rfl

/-- Ray evaluation of `(picardSublatticeEquiv hσ₀ hspan).symm` equals `wallFunctionalInt`. -/
@[simp, grind =]
theorem coe_picardSublatticeEquiv_symm_toToricPicardGroup {Φ : Fan i} {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤)
    (ψ : Φ.SupportFunction) (ρ : Φ.Ray) :
    ((picardSublatticeEquiv hσ₀ hspan).symm (Φ.toToricPicardGroup ψ) : Φ.Ray →₀ ℤ) ρ =
      wallFunctionalInt Φ hσ₀ hspan ρ (Φ.toToricPicardGroup ψ) := by
  let ψ' := ψ + Φ.ofCharacter (coneCharacterHom Φ hσ₀ hspan ψ)
  let D : picardConeZeroSubgroup Φ σ₀ := ⟨Φ.divisorOfSupportFunction ψ',
    (mem_picardConeZeroSubgroup_iff Φ σ₀ _).mpr ⟨⟨ψ', rfl⟩, fun ν hν ↦ by
      simp [ψ', map_add, Φ.divisorOfSupportFunction_ofCharacter,
        coneCharacterHom_rayGenerator Φ hσ₀ hspan ψ hν]⟩⟩
  have hD : picardSublatticeEquiv hσ₀ hspan D = Φ.toToricPicardGroup ψ := by
    rw [picardSublatticeEquiv_apply]
    change cartierRangeToPicardHom Φ ⟨Φ.divisorOfSupportFunction ψ', _⟩ = _
    rw [cartierRangeToPicardHom_divisorOfSupportFunction]; simp [ψ']
  rw [← hD, AddEquiv.symm_apply_apply, hD]
  simp [D, ψ', map_add, Φ.divisorOfSupportFunction_ofCharacter, add_comm]

scoped instance instModuleFiniteIntToricPicardGroup (Φ : Fan i) :
    Module.Finite ℤ Φ.ToricPicardGroup := by
  have : Module.Finite ℤ (Φ.Ray →₀ ℤ) := Module.Finite.of_basis Finsupp.basisSingleOne
  have : Module.Finite ℤ Φ.divisorOfSupportFunction.range.toIntSubmodule :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  let eSub : Φ.divisorOfSupportFunction.range.toIntSubmodule ≃ₗ[ℤ]
      Φ.divisorOfSupportFunction.range :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite ℤ Φ.divisorOfSupportFunction.range := Module.Finite.equiv eSub
  exact Module.Finite.of_surjective (cartierRangeToPicardHom Φ).toIntLinearMap
    (cartierRangeToPicardHom_surjective Φ)

/-- When `Φ` contains a full-dimensional cone, `Φ.ToricPicardGroup` is free over `ℤ`. -/
theorem module_free_toricPicardGroup {Φ : Fan i}
    (hfull : ∃ σ ∈ Φ.cones, Submodule.span ℝ (σ : Set V) = ⊤) :
    Module.Free ℤ Φ.ToricPicardGroup := by
  obtain ⟨σ₀, hσ₀, hspan⟩ := hfull
  have : Module.Free ℤ (Φ.Ray →₀ ℤ) := Module.Free.of_basis Finsupp.basisSingleOne
  let e : (picardConeZeroSubgroup Φ σ₀).toIntSubmodule ≃ₗ[ℤ] Φ.ToricPicardGroup :=
    { toFun := fun x ↦ picardSublatticeEquiv hσ₀ hspan ⟨x.1, x.2⟩
      invFun := fun p ↦ ⟨((picardSublatticeEquiv hσ₀ hspan).symm p).1,
        ((picardSublatticeEquiv hσ₀ hspan).symm p).2⟩
      left_inv := fun x ↦ Subtype.ext <| congrArg Subtype.val <|
        (picardSublatticeEquiv hσ₀ hspan).symm_apply_apply ⟨x.1, x.2⟩
      right_inv := fun p ↦ (picardSublatticeEquiv hσ₀ hspan).apply_symm_apply p
      map_add' := fun x y ↦ (picardSublatticeEquiv hσ₀ hspan).map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_smul' := fun r x ↦ by
        simpa using map_zsmul (picardSublatticeEquiv hσ₀ hspan) r ⟨x.1, x.2⟩ }
  exact Module.Free.of_equiv e

/-- On any complete fan `Φ`, `Φ.ToricPicardGroup` is free over `ℤ`. -/
theorem isComplete_module_free_toricPicardGroup {Φ : Fan i} (hΦ : Φ.IsComplete) :
    Module.Free ℤ Φ.ToricPicardGroup :=
  module_free_toricPicardGroup (exists_cone_span_eq_top_of_isComplete hΦ)

end NumericalAmplenessAndPicard

/-! ### 2. The Nef Cone and Ample Cone in `Pic(X_Φ)_ℝ` -/

section NefAndAmpleCone

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The rationalized Picard space `Pic(X_Φ)_ℚ = ℚ ⊗[ℤ] Φ.ToricPicardGroup`. -/
abbrev PicardRat (Φ : Fan i) : Type _ := ℚ ⊗[ℤ] Φ.ToricPicardGroup

/-- The real Picard vector space `Pic(X_Φ)_ℝ = ℝ ⊗[ℤ] Φ.ToricPicardGroup`. -/
abbrev PicardReal (Φ : Fan i) : Type _ := ℝ ⊗[ℤ] Φ.ToricPicardGroup

/-- Canonical real module topology on `PicardReal Φ`. -/
noncomputable scoped instance instTopologicalSpacePicardReal (Φ : Fan i) :
    TopologicalSpace (PicardReal Φ) := moduleTopology ℝ (PicardReal Φ)

scoped instance instIsModuleTopologyPicardReal (Φ : Fan i) :
    IsModuleTopology ℝ (PicardReal Φ) := ⟨rfl⟩

scoped instance instModuleFiniteRealPicardReal (Φ : Fan i) : Module.Finite ℝ (PicardReal Φ) :=
  inferInstance

scoped instance instModuleFiniteRatPicardRat (Φ : Fan i) : Module.Finite ℚ (PicardRat Φ) :=
  inferInstance

/-- Canonical lattice map `Φ.ToricPicardGroup →+ PicardReal Φ` sending `p ↦ 1 ⊗ₜ[ℤ] p`. -/
noncomputable def picardToReal (Φ : Fan i) : Φ.ToricPicardGroup →+ PicardReal Φ :=
  (TensorProduct.mk ℤ ℝ Φ.ToricPicardGroup 1).toAddMonoidHom

@[simp, grind =]
theorem picardToReal_apply (Φ : Fan i) (p : Φ.ToricPicardGroup) :
    picardToReal Φ p = (1 : ℝ) ⊗ₜ[ℤ] p := by rfl

/-- When `Φ` contains a full-dimensional cone, `picardToReal Φ` exhibits `Φ.ToricPicardGroup` as an
integral lattice (`TauCeti.Toric.IsIntegralLattice`) in `PicardReal Φ`. -/
theorem isIntegralLattice_picardToReal {Φ : Fan i}
    (hfull : ∃ σ ∈ Φ.cones, Submodule.span ℝ (σ : Set V) = ⊤) :
    IsIntegralLattice (picardToReal Φ) :=
  ⟨module_free_toricPicardGroup hfull, inferInstance,
    TensorProduct.isBaseChange ℤ Φ.ToricPicardGroup ℝ⟩

/-- Real extension of `wallFunctionalInt Φ hσ hspan ρ` to `PicardReal Φ →ₗ[ℝ] ℝ`. -/
noncomputable def wallFunctionalReal (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) (ρ : Φ.Ray) : PicardReal Φ →ₗ[ℝ] ℝ :=
  LinearMap.liftBaseChange ℝ
    ((Algebra.ofId ℤ ℝ).toLinearMap.comp (wallFunctionalInt Φ hσ hspan ρ).toIntLinearMap)

@[simp, grind =]
theorem wallFunctionalReal_tmul_one (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) (ρ : Φ.Ray) (p : Φ.ToricPicardGroup) :
    wallFunctionalReal Φ hσ hspan ρ ((1 : ℝ) ⊗ₜ[ℤ] p) =
      (wallFunctionalInt Φ hσ hspan ρ p : ℝ) := by
  simp [wallFunctionalReal]

@[grind =]
theorem wallFunctionalReal_picardToReal (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) (ρ : Φ.Ray) (p : Φ.ToricPicardGroup) :
    wallFunctionalReal Φ hσ hspan ρ (picardToReal Φ p) =
      (wallFunctionalInt Φ hσ hspan ρ p : ℝ) :=
  wallFunctionalReal_tmul_one Φ hσ hspan ρ p

theorem wallFunctionalReal_eq_zero_of_le (Φ : Fan i) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) {ρ : Φ.Ray} (hρ : ρ.toCone.1 ≤ σ) :
    wallFunctionalReal Φ hσ hspan ρ = 0 := by
  ext p; simp [wallFunctionalReal, wallFunctionalInt_eq_zero_of_le Φ hσ hspan hρ]

theorem wallFunctionalReal_eq_realCharacter {Φ : Fan i}
    (hfull : ∃ σ ∈ Φ.cones, Submodule.span ℝ (σ : Set V) = ⊤)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ : Set V) = ⊤)
    (ρ : Φ.Ray) :
    wallFunctionalReal Φ hσ hspan ρ =
      (isIntegralLattice_picardToReal hfull).realCharacter (wallFunctionalInt Φ hσ hspan ρ) :=
  (isIntegralLattice_picardToReal hfull).eq_realCharacter fun p ↦
    wallFunctionalReal_picardToReal Φ hσ hspan ρ p

/-- **The nef cone** `Nef(X_Φ) ⊆ PicardReal Φ`, cut out on `PicardReal Φ` by the upper-convexity
halfspaces `0 ≤ wallFunctionalReal Φ σ.2 hspan ρ`. -/
noncomputable def nefCone (Φ : Fan i) : PointedCone ℝ (PicardReal Φ) :=
  ⨅ (σ : Φ.cones) (hspan : Submodule.span ℝ (σ.1 : Set V) = ⊤) (ρ : Φ.Ray),
    PointedCone.dual (LinearMap.id : Module.Dual ℝ (PicardReal Φ) →ₗ[ℝ] _)
      {wallFunctionalReal Φ σ.2 hspan ρ}

theorem nefCone_def (Φ : Fan i) :
    nefCone Φ = ⨅ (σ : Φ.cones) (hspan : Submodule.span ℝ (σ.1 : Set V) = ⊤) (ρ : Φ.Ray),
      PointedCone.dual (LinearMap.id : Module.Dual ℝ (PicardReal Φ) →ₗ[ℝ] _)
        {wallFunctionalReal Φ σ.2 hspan ρ} := by rfl

/-- **The ample cone** `Amp(X_Φ)_ℝ = interior (Nef(X_Φ))` inside `PicardReal Φ`. -/
noncomputable def ampleCone (Φ : Fan i) : Set (PicardReal Φ) :=
  interior (nefCone Φ : Set (PicardReal Φ))

theorem ampleCone_def (Φ : Fan i) :
    ampleCone Φ = interior (nefCone Φ : Set (PicardReal Φ)) := by rfl

/-- On any complete fan `Φ`, `nefCone Φ` is cut out by the maximal-cone wall functionals. -/
theorem mem_nefCone_iff_forall_wallFunctionalReal {Φ : Fan i} (hΦ : Φ.IsComplete)
    (x : PicardReal Φ) :
    x ∈ nefCone Φ ↔
      ∀ (σ : PointedCone ℝ V) (hσ : Maximal (· ∈ Φ.cones) σ) (ρ : Φ.Ray),
        0 ≤ wallFunctionalReal Φ hσ.prop (isComplete_span_eq_top_of_maximal hΦ hσ) ρ x := by
  simp only [nefCone, Submodule.mem_iInf, PointedCone.mem_dual, Set.mem_singleton_iff,
    forall_eq, LinearMap.id_apply]
  refine ⟨fun h σ hσ ρ ↦ h ⟨σ, hσ.prop⟩ (isComplete_span_eq_top_of_maximal hΦ hσ) ρ,
    fun h ⟨τ, hτ⟩ hspan_τ ρ ↦ ?_⟩
  obtain ⟨σ, hτσ, hσmax⟩ := Φ.finite_cones.exists_le_maximal hτ
  let hspan_σ := isComplete_span_eq_top_of_maximal hΦ hσmax
  have hint_eq : wallFunctionalInt Φ hτ hspan_τ ρ = wallFunctionalInt Φ hσmax.prop hspan_σ ρ :=
    AddMonoidHom.ext fun p ↦ by
      obtain ⟨ψ, hψ⟩ := Φ.toToricPicardGroup_surjective p; rw [← hψ]
      simp only [wallFunctionalInt_toToricPicardGroup, add_left_inj]
      have hm_eq : coneCharacterHom Φ hτ hspan_τ ψ = coneCharacterHom Φ hσmax.prop hspan_σ ψ :=
        eq_of_rayGenerator_eq_of_span_eq_top hτ hspan_τ fun ν hν ↦ by
          rw [coneCharacterHom_rayGenerator Φ hτ hspan_τ ψ hν,
            coneCharacterHom_rayGenerator Φ hσmax.prop hspan_σ ψ (hν.trans hτσ)]
      rw [hm_eq]
  rw [wallFunctionalReal, hint_eq]; exact h σ hσmax ρ

private theorem isLatticeRational_of_cut_by_characters {L W : Type*} [AddCommGroup L]
    [AddCommGroup W] [Module ℝ W] {j : L →+ W} (hj : IsIntegralLattice j)
    (S : Finset (L →+ ℤ)) :
    IsLatticeRational j
      (PointedCone.dual (LinearMap.id : Module.Dual ℝ W →ₗ[ℝ] Module.Dual ℝ W)
        (hj.realCharacter '' (S : Set (L →+ ℤ)))) := by
  classical
  let _ := hj.free; let _ := hj.finite
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, PointedCone.dual_empty]
    let b := Module.finBasis ℤ L
    let bW := hj.isBaseChange.basis b
    let s₀ : Finset L := Finset.univ.image b ∪ Finset.univ.image (fun k ↦ -b k)
    refine isLatticeRational_iff.mpr ⟨s₀, le_antisymm ?_ le_top⟩
    intro w _; rw [← bW.sum_repr w]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [show bW k = j (b k) by simpa using hj.isBaseChange.basis_apply b k]
    rcases le_total 0 (bW.repr w k) with hnn | hnp
    · exact PointedCone.smul_mem _ hnn (PointedCone.subset_hull
        ⟨b k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)), rfl⟩)
    · rw [show (bW.repr w k) • j (b k) = (-bW.repr w k) • j (-b k) by simp]
      exact PointedCone.smul_mem _ (neg_nonneg.mpr hnp) (PointedCone.subset_hull
        ⟨-b k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)), rfl⟩)
  | @insert φ S _ ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, PointedCone.dual_insert, inf_comm]
    obtain ⟨t, ht⟩ := isLatticeRational_iff.mp ih
    rw [ht, ← Finset.coe_image, ← Finset.hull_halfspaceGenerators]
    let t' : Finset L := t.filter (fun u ↦ 0 ≤ φ u) ∪
      ((t ×ˢ t).filter (fun p ↦ 0 < φ p.1 ∧ φ p.2 < 0)).image
        (fun p ↦ (-φ p.2) • p.1 + (φ p.1) • p.2)
    refine isLatticeRational_iff.mpr ⟨t', congrArg (PointedCone.hull ℝ) ?_⟩
    ext w
    simp only [Finset.mem_coe, Finset.mem_halfspaceGenerators_iff, Finset.mem_image, Set.mem_image]
    constructor
    · rintro (⟨⟨u, hu, rfl⟩, hfu⟩ | ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hfu, hfv, rfl⟩)
      · rw [hj.realCharacter_apply] at hfu
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hu, by exact_mod_cast hfu⟩)), rfl⟩
      · rw [hj.realCharacter_apply] at hfu hfv
        exact ⟨(-φ v) • u + (φ u) • v, Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
            by exact_mod_cast hfu, by exact_mod_cast hfv⟩, rfl⟩)), by
          simp [LinearMap.boundaryCombination_def, map_add, map_zsmul, Int.cast_smul_eq_zsmul]⟩
    · rintro ⟨x, hx, rfl⟩
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx₁ | hx₂
      · obtain ⟨hx_t, hx_nn⟩ := Finset.mem_filter.mp hx₁
        exact Or.inl ⟨⟨x, hx_t, rfl⟩, by rw [hj.realCharacter_apply]; exact_mod_cast hx_nn⟩
      · obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp hx₂
        obtain ⟨huv, hfu, hfv⟩ := Finset.mem_filter.mp hp
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        exact Or.inr ⟨j u, ⟨u, hu, rfl⟩, j v, ⟨v, hv, rfl⟩,
          by rw [hj.realCharacter_apply]; exact_mod_cast hfu,
          by rw [hj.realCharacter_apply]; exact_mod_cast hfv,
          by simp [LinearMap.boundaryCombination_def, map_add, map_zsmul, Int.cast_smul_eq_zsmul]⟩

private noncomputable def nefWallFinset {Φ : Fan i} (hΦ : Φ.IsComplete) :
    Finset (Φ.ToricPicardGroup →+ ℤ) := by
  classical
  let _ := Fintype.ofFinite Φ.cones; let _ := Fintype.ofFinite Φ.Ray
  exact (Finset.univ ×ˢ Finset.univ).image fun p : Φ.cones × Φ.Ray ↦
    if h : Maximal (· ∈ Φ.cones) p.1.1 then
      wallFunctionalInt Φ p.1.2 (isComplete_span_eq_top_of_maximal hΦ h) p.2
    else 0

private theorem nefCone_eq_dual_nefWallFinset {Φ : Fan i} (hΦ : Φ.IsComplete) :
    nefCone Φ = PointedCone.dual (LinearMap.id : Module.Dual ℝ (PicardReal Φ) →ₗ[ℝ] _)
      ((isIntegralLattice_picardToReal (exists_cone_span_eq_top_of_isComplete hΦ)).realCharacter ''
        (nefWallFinset hΦ : Set (Φ.ToricPicardGroup →+ ℤ))) := by
  classical
  let _ := Fintype.ofFinite Φ.cones; let _ := Fintype.ofFinite Φ.Ray
  let hfull := exists_cone_span_eq_top_of_isComplete hΦ
  ext x; rw [mem_nefCone_iff_forall_wallFunctionalReal hΦ, PointedCone.mem_dual]
  constructor
  · rintro hx _ ⟨φ, hφ, rfl⟩
    obtain ⟨⟨σ, ρ⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hφ)
    split_ifs with hmax
    · rw [LinearMap.id_apply, ← wallFunctionalReal_eq_realCharacter hfull]
      exact hx σ.1 hmax ρ
    · simp
  · intro hx σ hσ ρ
    rw [wallFunctionalReal_eq_realCharacter hfull]
    refine hx ⟨_, Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(⟨σ, hσ.prop⟩, ρ), Finset.mem_univ _, ?_⟩), rfl⟩
    split_ifs with hnot
    · rfl
    · exact (hnot hσ).elim

/-- An integral Picard class `p` is nef iff `picardToReal Φ p ∈ nefCone Φ`. -/
theorem isNefPicardClass_iff_mem_nefCone {Φ : Fan i} (hΦ : Φ.IsComplete)
    (p : Φ.ToricPicardGroup) :
    IsNefPicardClass Φ p ↔ picardToReal Φ p ∈ nefCone Φ := by
  obtain ⟨ψ, hψ⟩ := Φ.toToricPicardGroup_surjective p; rw [← hψ]
  rw [isNefPicardClass_iff_forall_wallFunctionalInt hΦ,
    mem_nefCone_iff_forall_wallFunctionalReal hΦ]
  refine ⟨fun h σ hσ ρ ↦ ?_, fun h σ hσ ρ ↦ ?_⟩
  · rw [wallFunctionalReal_picardToReal]; exact_mod_cast h σ hσ ρ
  · have h' := h σ hσ ρ; rw [wallFunctionalReal_picardToReal] at h'; exact_mod_cast h'

/-- Rational polyhedrality of the nef cone `nefCone Φ` on a complete fan `Φ`. -/
theorem isLatticeRational_nefCone {Φ : Fan i} (hΦ : Φ.IsComplete) :
    IsLatticeRational (picardToReal Φ) (nefCone Φ) := by
  rw [nefCone_eq_dual_nefWallFinset hΦ]
  exact isLatticeRational_of_cut_by_characters
    (isIntegralLattice_picardToReal (exists_cone_span_eq_top_of_isComplete hΦ)) (nefWallFinset hΦ)

/-- Finite generation of `nefCone Φ` on a complete fan `Φ`. -/
theorem fg_nefCone {Φ : Fan i} (hΦ : Φ.IsComplete) : (nefCone Φ).FG :=
  (isLatticeRational_nefCone hΦ).fg

/-- On a complete fan `Φ`, `nefCone Φ` is the conical hull of the integral nef Picard classes. -/
theorem nefCone_eq_hull_nef {Φ : Fan i} (hΦ : Φ.IsComplete) :
    nefCone Φ = PointedCone.hull ℝ (picardToReal Φ '' {p | IsNefPicardClass Φ p}) := by
  obtain ⟨s, hs⟩ := isLatticeRational_iff.mp (isLatticeRational_nefCone hΦ)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [hs]
    refine Submodule.span_mono (Set.image_mono fun p hp ↦ ?_)
    rw [Set.mem_ofPred_eq, isNefPicardClass_iff_mem_nefCone hΦ, hs]
    exact PointedCone.subset_hull ⟨p, hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩; exact (isNefPicardClass_iff_mem_nefCone hΦ p).mp hp

/-- Salience (strong convexity) of `nefCone Φ` on a complete fan `Φ`. -/
theorem salient_nefCone {Φ : Fan i} (hΦ : Φ.IsComplete) :
    ((nefCone Φ : PointedCone ℝ (PicardReal Φ)) : ConvexCone ℝ (PicardReal Φ)).Salient := by
  intro x hx hx0 hnx; apply hx0
  obtain ⟨⟨τ, hτ⟩⟩ := hΦ.nonempty_cones
  obtain ⟨σ₀, -, hσ₀_max⟩ := Φ.finite_cones.exists_le_maximal hτ
  let hspan₀ := isComplete_span_eq_top_of_maximal hΦ hσ₀_max
  have hzero_wall (ρ : Φ.Ray) : wallFunctionalReal Φ hσ₀_max.prop hspan₀ ρ x = 0 := by
    have h₁ := (mem_nefCone_iff_forall_wallFunctionalReal hΦ x).mp hx σ₀ hσ₀_max ρ
    have h₂ := (mem_nefCone_iff_forall_wallFunctionalReal hΦ (-x)).mp hnx σ₀ hσ₀_max ρ
    rw [map_neg] at h₂; linarith
  let embZ : Φ.ToricPicardGroup →ₗ[ℤ] (Φ.Ray →₀ ℤ) :=
    (picardConeZeroSubgroup Φ σ₀).subtype.toIntLinearMap.comp
      (picardSublatticeEquiv hσ₀_max.prop hspan₀).symm.toAddMonoidHom.toIntLinearMap
  have hembZ_inj : Function.Injective embZ :=
    Subtype.val_injective.comp (picardSublatticeEquiv hσ₀_max.prop hspan₀).symm.injective
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) embZ hembZ_inj
  rw [map_zero]
  let projR (ρ : Φ.Ray) : (ℝ ⊗[ℤ] (Φ.Ray →₀ ℤ)) →ₗ[ℝ] ℝ :=
    LinearMap.liftBaseChange ℝ ((Algebra.ofId ℤ ℝ).toLinearMap.comp (Finsupp.lapply (R := ℤ) ρ))
  have hproj_zero (ρ : Φ.Ray) : projR ρ (LinearMap.lTensor ℝ embZ x) = 0 := by
    have hcomp : (projR ρ).restrictScalars ℤ ∘ₗ LinearMap.lTensor ℝ embZ =
        (wallFunctionalReal Φ hσ₀_max.prop hspan₀ ρ).restrictScalars ℤ :=
      TensorProduct.ext' fun r p ↦ by
        obtain ⟨ψ, hψ⟩ := Φ.toToricPicardGroup_surjective p; rw [← hψ]
        change projR ρ (r ⊗ₜ[ℤ] ((picardSublatticeEquiv hσ₀_max.prop hspan₀).symm _).1) =
          wallFunctionalReal Φ hσ₀_max.prop hspan₀ ρ (r ⊗ₜ[ℤ] _)
        simp only [projR, wallFunctionalReal, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
          Finsupp.lapply_apply, coe_picardSublatticeEquiv_symm_toToricPicardGroup,
          AddMonoidHom.coe_toIntLinearMap]
    exact DFunLike.congr_fun hcomp x |>.trans (hzero_wall ρ)
  let bRay : Module.Basis Φ.Ray ℤ (Φ.Ray →₀ ℤ) := Finsupp.basisSingleOne
  let bRayR : Module.Basis Φ.Ray ℝ (ℝ ⊗[ℤ] (Φ.Ray →₀ ℤ)) :=
    (TensorProduct.isBaseChange ℤ (Φ.Ray →₀ ℤ) ℝ).basis bRay
  refine bRayR.ext_elem fun ρ ↦ ?_
  rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply]
  have hcoord_eq : bRayR.coord ρ = projR ρ := bRayR.ext fun ν ↦ by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self]
    have hbν : bRayR ν = (1 : ℝ) ⊗ₜ[ℤ] Finsupp.single ν 1 := by
      simpa [bRayR, bRay] using (TensorProduct.isBaseChange ℤ (Φ.Ray →₀ ℤ) ℝ).basis_apply bRay ν
    rw [hbν]; simp [projR, Finsupp.single_apply]
  rw [hcoord_eq]; exact hproj_zero ρ

/-- Strong convexity identity `(nefCone Φ) ∩ -(nefCone Φ) = {0}` on a complete fan `Φ`. -/
theorem nefCone_inter_neg_eq_singleton_zero {Φ : Fan i} (hΦ : Φ.IsComplete) :
    (nefCone Φ : Set (PicardReal Φ)) ∩ -(nefCone Φ : Set (PicardReal Φ)) = {0} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_neg, SetLike.mem_coe, Set.mem_singleton_iff]
  exact ⟨fun ⟨hx, hnx⟩ ↦ by_contra fun hx0 ↦ @salient_nefCone _ _ _ _ _ _ Φ hΦ x hx hx0 hnx,
    by rintro rfl; simp [(nefCone Φ).zero_mem]⟩

/-- On a complete fan `Φ`, `nefCone Φ` is a rational strongly convex polyhedral cone. -/
theorem isToricCone_nefCone {Φ : Fan i} (hΦ : Φ.IsComplete) :
    IsToricCone (picardToReal Φ) (nefCone Φ) :=
  ⟨isLatticeRational_nefCone hΦ, salient_nefCone hΦ⟩

/-- Strict wall-functional characterization of `ampleCone Φ = interior (nefCone Φ)` on a projective
toric fan `Φ`. -/
theorem mem_ampleCone_iff_forall_wallFunctionalReal {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    (x : PicardReal Φ) :
    x ∈ ampleCone Φ ↔
      ∀ (σ : PointedCone ℝ V) (hσ : Maximal (· ∈ Φ.cones) σ) (ρ : Φ.Ray),
        ¬ ρ.toCone.1 ≤ σ →
          0 < wallFunctionalReal Φ hσ.prop
            (isComplete_span_eq_top_of_maximal hproj.isComplete hσ) ρ x := by
  classical
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  let _ := ModuleTopology.continuousSMul ℝ (PicardReal Φ)
  have hΦ := hproj.isComplete
  let U : Set (PicardReal Φ) :=
    {y : PicardReal Φ | ∀ (σ : PointedCone ℝ V) (hσ : Maximal (· ∈ Φ.cones) σ) (ρ : Φ.Ray),
      ¬ ρ.toCone.1 ≤ σ →
        0 < wallFunctionalReal Φ hσ.prop (isComplete_span_eq_top_of_maximal hΦ hσ) ρ y}
  have hU_open : IsOpen U := by
    let wallOpen (σ : Φ.cones) (ρ : Φ.Ray) : Set (PicardReal Φ) :=
      if h : Maximal (· ∈ Φ.cones) σ.1 ∧ ¬ ρ.toCone.1 ≤ σ.1 then
        (wallFunctionalReal Φ σ.2 (isComplete_span_eq_top_of_maximal hΦ h.1) ρ) ⁻¹'
          Set.Ioi (0 : ℝ)
      else Set.univ
    have hU_eq : U = ⋂ (σ : Φ.cones) (ρ : Φ.Ray), wallOpen σ ρ := by
      ext y; simp only [U, wallOpen, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hy σ ρ; split_ifs with h
        · exact hy σ.1 h.1 ρ h.2
        · trivial
      · intro hy σ hσ ρ hρ
        have h := hy ⟨σ, hσ.prop⟩ ρ
        split_ifs at h with hc
        · exact h
        · exact (hc ⟨hσ, hρ⟩).elim
    rw [hU_eq]
    refine isOpen_iInter_of_finite fun σ ↦ isOpen_iInter_of_finite fun ρ ↦ ?_
    dsimp only [wallOpen]; split_ifs with h
    · exact isOpen_Ioi.preimage (IsModuleTopology.continuous_of_linearMap
        (wallFunctionalReal Φ σ.2 (isComplete_span_eq_top_of_maximal hΦ h.1) ρ))
    · exact isOpen_univ
  have hU_sub : U ⊆ (nefCone Φ : Set (PicardReal Φ)) := fun y hy ↦ by
    rw [SetLike.mem_coe, mem_nefCone_iff_forall_wallFunctionalReal hΦ]
    intro σ hσ ρ
    by_cases hρ : ρ.toCone.1 ≤ σ
    · rw [wallFunctionalReal_eq_zero_of_le Φ hσ.prop _ hρ, LinearMap.zero_apply]
    · exact (hy σ hσ ρ hρ).le
  refine ⟨fun hx σ hσ ρ hρ ↦ ?_, fun hx ↦ interior_maximal hU_sub hU_open hx⟩
  obtain ⟨p₀, ψ₀, rfl, hψ₀⟩ := hproj.exists_ample
  have hp₀_pos : 0 < wallFunctionalReal Φ hσ.prop
      (isComplete_span_eq_top_of_maximal hΦ hσ) ρ (picardToReal Φ (Φ.toToricPicardGroup ψ₀)) := by
    rw [wallFunctionalReal_picardToReal, wallFunctionalInt_toToricPicardGroup]
    have hnum := (isAmplePicardClass_iff_forall_maximal_of_isComplete hΦ ψ₀).mp
      ((isAmplePicardClass_toToricPicardGroup Φ ψ₀).mpr hψ₀) σ hσ
      (coneCharacterHom Φ hσ.prop (isComplete_span_eq_top_of_maximal hΦ hσ) ψ₀)
      (fun ν hν ↦ coneCharacterHom_rayGenerator Φ hσ.prop _ ψ₀ hν) ρ hρ
    exact_mod_cast (by omega : 0 < coneCharacterHom Φ hσ.prop _ ψ₀ (Φ.rayGenerator ρ) +
      Φ.divisorOfSupportFunction ψ₀ ρ)
  let v₀ : PicardReal Φ := picardToReal Φ (Φ.toToricPicardGroup ψ₀)
  let g : ℝ → PicardReal Φ := fun t ↦ x - t • v₀
  have hg : Continuous g :=
    (continuous_const (y := x)).sub (continuous_id'.smul (continuous_const (y := v₀)))
  have hg0 : g 0 ∈ ampleCone Φ := by simpa [g] using hx
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp <|
    hg.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hg0)
  have hmem : g (ε / 2) ∈ nefCone Φ := interior_subset <| hε_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]
    exact half_lt_self hε_pos
  have hnn := (mem_nefCone_iff_forall_wallFunctionalReal hΦ _).mp hmem σ hσ ρ
  simp only [g, v₀, map_sub, map_smul, smul_eq_mul] at hnn
  nlinarith [half_pos hε_pos]

/-- On a projective toric fan `Φ`, an integral Picard class `p` is ample iff `picardToReal Φ p`
lies in `ampleCone Φ`. -/
theorem isAmplePicardClass_iff_mem_ampleCone {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    (p : Φ.ToricPicardGroup) :
    IsAmplePicardClass Φ p ↔ picardToReal Φ p ∈ ampleCone Φ := by
  obtain ⟨ψ, hψ⟩ := Φ.toToricPicardGroup_surjective p; rw [← hψ]
  rw [mem_ampleCone_iff_forall_wallFunctionalReal hproj,
    isAmplePicardClass_iff_forall_maximal_of_isComplete hproj.isComplete ψ]
  refine ⟨fun h σ hσ ρ hρ ↦ ?_, fun h σ hσ m hm ρ hρ ↦ ?_⟩
  · let hspan := isComplete_span_eq_top_of_maximal hproj.isComplete hσ
    rw [wallFunctionalReal_picardToReal, wallFunctionalInt_toToricPicardGroup]
    have hlt := h σ hσ (coneCharacterHom Φ hσ.prop hspan ψ)
      (fun ν hν ↦ coneCharacterHom_rayGenerator Φ hσ.prop hspan ψ hν) ρ hρ
    exact_mod_cast (by omega : 0 < coneCharacterHom Φ hσ.prop hspan ψ (Φ.rayGenerator ρ) +
      Φ.divisorOfSupportFunction ψ ρ)
  · let hspan := isComplete_span_eq_top_of_maximal hproj.isComplete hσ
    have hm_eq : m = coneCharacterHom Φ hσ.prop hspan ψ :=
      eq_of_rayGenerator_eq_of_span_eq_top hσ.prop hspan fun ν hν ↦
        (hm ν hν).trans (coneCharacterHom_rayGenerator Φ hσ.prop hspan ψ hν).symm
    subst hm_eq
    have hpos := h σ hσ ρ hρ
    rw [wallFunctionalReal_picardToReal, wallFunctionalInt_toToricPicardGroup] at hpos
    have hposZ : 0 < coneCharacterHom Φ hσ.prop hspan ψ (Φ.rayGenerator ρ) +
        Φ.divisorOfSupportFunction ψ ρ := by exact_mod_cast hpos
    omega

/-- Nonemptiness of the interior `ampleCone Φ` on a projective toric fan `Φ`. -/
theorem nonempty_ampleCone {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) :
    (ampleCone Φ).Nonempty := by
  obtain ⟨p₀, hp₀⟩ := hproj.exists_ample
  exact ⟨picardToReal Φ p₀, (isAmplePicardClass_iff_mem_ampleCone hproj p₀).mp hp₀⟩

/-- Full-dimensionality of `nefCone Φ` inside `PicardReal Φ` on a projective toric fan `Φ`. -/
theorem span_nefCone_eq_top {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) :
    Submodule.span ℝ (nefCone Φ : Set (PicardReal Φ)) = ⊤ := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  let _ := ModuleTopology.continuousSMul ℝ (PicardReal Φ)
  obtain ⟨x₀, hx₀⟩ := nonempty_ampleCone hproj
  rw [eq_top_iff]; intro v _
  let g : ℝ → PicardReal Φ := fun t ↦ x₀ + t • v
  have hg : Continuous g :=
    (continuous_const (y := x₀)).add (continuous_id'.smul (continuous_const (y := v)))
  have hg0 : g 0 ∈ ampleCone Φ := by simpa [g] using hx₀
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp <|
    hg.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hg0)
  let t := ε / 2
  have ht_pos : 0 < t := half_pos hε_pos
  have h1 : g t ∈ nefCone Φ := interior_subset <| hε_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hε_pos
  have hv_eq : v = t⁻¹ • (g t - x₀) := by simp [g, inv_smul_smul₀ ht_pos.ne']
  rw [hv_eq]
  exact Submodule.smul_mem _ _
    (Submodule.sub_mem _ (Submodule.subset_span h1) (Submodule.subset_span (interior_subset hx₀)))

/-- Positive conical-hull identity identifying `ampleCone Φ` with the `ℝ₊`-cone generated by the
integral ample Picard classes. -/
theorem ampleCone_eq_convexConeHull_ample {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) :
    ampleCone Φ =
      (ConvexCone.hull ℝ (picardToReal Φ '' {p : Φ.ToricPicardGroup | IsAmplePicardClass Φ p}) :
        Set (PicardReal Φ)) := by
  classical
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
  let _ := ModuleTopology.continuousSMul ℝ (PicardReal Φ)
  have hΦ := hproj.isComplete
  have hamp_smul {c : ℝ} (hc : 0 < c) {y : PicardReal Φ} (hy : y ∈ ampleCone Φ) :
      c • y ∈ ampleCone Φ := by
    rw [mem_ampleCone_iff_forall_wallFunctionalReal hproj] at hy ⊢
    exact fun σ hσ ρ hρ ↦ by rw [map_smul, smul_eq_mul]; exact mul_pos hc (hy σ hσ ρ hρ)
  refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨p₀, hp₀⟩ := hproj.exists_ample
    let v₀ : PicardReal Φ := picardToReal Φ p₀
    let g : ℝ → PicardReal Φ := fun t ↦ x - t • v₀
    have hg : Continuous g :=
      (continuous_const (y := x)).sub (continuous_id'.smul (continuous_const (y := v₀)))
    have hg0 : g 0 ∈ ampleCone Φ := by simpa [g] using hx
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp <|
      hg.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hg0)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    have hN₀_pos : 0 < N₀ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hN₀; linarith
    have hinv_pos : (0 : ℝ) < ((N₀ : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN₀_pos)
    have hinv_lt : ((N₀ : ℝ))⁻¹ < ε := by
      rw [inv_lt_comm₀ (Nat.cast_pos.mpr hN₀_pos) hε_pos]; simpa using hN₀
    let y := g ((N₀ : ℝ))⁻¹
    obtain ⟨s, hs⟩ := isLatticeRational_iff.mp (isLatticeRational_nefCone hΦ)
    have hy_s : y ∈ PointedCone.hull ℝ (Set.range fun q : s ↦ picardToReal Φ q.1) := by
      rw [show Set.range (fun q : s ↦ picardToReal Φ q.1) = picardToReal Φ '' (s : Set _) by
        ext; simp, ← hs]
      exact interior_subset <| hε_ball <| by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hinv_pos]; exact hinv_lt
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hy_s
    let Spos : Finset s := Finset.univ.filter fun q : s ↦ 0 < (c q : ℝ)
    have hy_sum : y = ∑ q ∈ Spos, (c q : ℝ) • picardToReal Φ q.1 := by
      rw [← hc]; symm
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
      have h0 : (c q : ℝ) = 0 := le_antisymm
        (not_lt.mp fun hlt ↦ hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlt⟩)) (c q).2
      simp [h0]
    let C_amp := ConvexCone.hull ℝ
      (picardToReal Φ '' {p : Φ.ToricPicardGroup | IsAmplePicardClass Φ p})
    rcases Spos.eq_empty_or_nonempty with hemp | hne
    · have hy0 : y = 0 := by simp [hy_sum, hemp]
      rw [eq_of_sub_eq_zero hy0]
      exact C_amp.smul_mem hinv_pos (ConvexCone.subset_hull ⟨p₀, hp₀, rfl⟩)
    · let cSum : ℝ := ∑ q ∈ Spos, (c q : ℝ)
      have hcSum_pos : 0 < cSum := Finset.sum_pos (fun _ hq ↦ (Finset.mem_filter.mp hq).2) hne
      obtain ⟨K, hK⟩ := exists_nat_gt (2 * (N₀ : ℝ) * cSum)
      have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hK; nlinarith
      let δ : ℝ := ((N₀ : ℝ))⁻¹ - cSum / (K : ℝ)
      have hδ_pos : 0 < δ := by
        have hn_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀_pos
        have hpos2N : (0 : ℝ) < 2 * N₀ := by positivity
        have h1 : cSum / (K : ℝ) < (2 * (N₀ : ℝ))⁻¹ := by
          rw [div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)]
          have hmul : (2 * (N₀ : ℝ)) * cSum < (2 * (N₀ : ℝ)) * ((2 * (N₀ : ℝ))⁻¹ * (K : ℝ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos2N.ne', one_mul]; exact hK
          exact lt_of_mul_lt_mul_left hmul hpos2N.le
        have h2 : (2 * (N₀ : ℝ))⁻¹ < ((N₀ : ℝ))⁻¹ :=
          (inv_lt_inv₀ hpos2N hn_pos).mpr (by linarith)
        dsimp [δ]; linarith
      have hx_decomp : x = δ • picardToReal Φ p₀ +
          ∑ q ∈ Spos, ((c q : ℝ) / (K : ℝ)) • picardToReal Φ (K • q.1 + p₀) := by
        have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
        have hterm (q : s) : ((c q : ℝ) / (K : ℝ)) • picardToReal Φ (K • q.1 + p₀) =
            (c q : ℝ) • picardToReal Φ q.1 + ((c q : ℝ) / (K : ℝ)) • picardToReal Φ p₀ := by
          rw [map_add, map_nsmul, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
            div_mul_cancel₀ _ hK0]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_div, ← hy_sum]
        dsimp [δ, y, g, v₀, cSum]; rw [sub_smul]; abel
      have hterm_mem : ∀ q ∈ Spos,
          ((c q : ℝ) / (K : ℝ)) • picardToReal Φ (K • q.1 + p₀) ∈ C_amp := fun q hq ↦ by
        refine C_amp.smul_mem (div_pos (Finset.mem_filter.mp hq).2 (Nat.cast_pos.mpr hK_pos))
          (ConvexCone.subset_hull ⟨_, ?_, rfl⟩)
        rw [Set.mem_ofPred_eq, isAmplePicardClass_iff_mem_ampleCone hproj,
          mem_ampleCone_iff_forall_wallFunctionalReal hproj]
        intro σ hσ ρ hρ
        have hq_nef : picardToReal Φ q.1 ∈ nefCone Φ := by
          rw [hs]; exact PointedCone.subset_hull ⟨q.1, q.2, rfl⟩
        have hq_nn := (mem_nefCone_iff_forall_wallFunctionalReal hΦ _).mp hq_nef σ hσ ρ
        have hp₀_pos := (mem_ampleCone_iff_forall_wallFunctionalReal hproj _).mp
          ((isAmplePicardClass_iff_mem_ampleCone hproj p₀).mp hp₀) σ hσ ρ hρ
        rw [map_add, map_nsmul, map_add, map_nsmul, nsmul_eq_mul]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hq_nn) hp₀_pos
      rw [hx_decomp]
      refine C_amp.add_mem (C_amp.smul_mem hδ_pos (ConvexCone.subset_hull ⟨p₀, hp₀, rfl⟩)) ?_
      have hsum_mem : ∀ (T : Finset s), T.Nonempty → (∀ q ∈ T, q ∈ Spos) →
          (∑ q ∈ T, ((c q : ℝ) / (K : ℝ)) • picardToReal Φ (K • q.1 + p₀)) ∈ C_amp := by
        intro T hT
        induction hT using Finset.Nonempty.cons_induction with
        | singleton q =>
          intro hsub; rw [Finset.sum_singleton]
          exact hterm_mem q (hsub q (Finset.mem_singleton_self q))
        | cons q T _ _ ih =>
          intro hsub; rw [Finset.sum_cons]
          exact C_amp.add_mem (hterm_mem q (hsub q (Finset.mem_cons_self q T)))
            (ih fun z hz ↦ hsub z (Finset.mem_cons_of_mem hz))
      exact hsum_mem Spos hne fun _ h ↦ h
  · let C_open : ConvexCone ℝ (PicardReal Φ) :=
      { carrier := ampleCone Φ
        smul_mem' := fun c hc _ hy ↦ hamp_smul hc hy
        add_mem' := fun {u} hu {v} hv ↦ by
          have hmid := (nefCone Φ).convex.interior (a := 2⁻¹) (b := 2⁻¹)
            hu hv (by norm_num) (by norm_num) (by norm_num)
          simpa [smul_add] using hamp_smul (by norm_num : (0 : ℝ) < 2) hmid }
    exact ConvexCone.hull_min
      (fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ (isAmplePicardClass_iff_mem_ampleCone hproj p).mp hp)
      (C := C_open)

end NefAndAmpleCone

end Papers.arxiv_2102_02686
