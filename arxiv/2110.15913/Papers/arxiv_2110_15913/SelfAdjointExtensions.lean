module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2110_15913.BoundaryValues

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Self-Adjoint Extensions of Minimal Sturm–Liouville Operators

This module formalizes the complete parametrization, self-adjointness, exhaustiveness, mutual
exclusivity, and parameter uniqueness for all self-adjoint extensions of `T_min` in both the
quasi-regular (two-limit-circle) case (`T_{γ,δ}` on `[0, π)²` and `T_{φ,R}` on `[0, π) × SL(2, ℝ)`)
and the left-limit-circle / right-limit-point case (`T_γ` on `[0, π)`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.15913».slSepExt`, `Papers.«arxiv-2110.15913».slCoupledExt`,
  `Papers.«arxiv-2110.15913».isSelfAdjoint_slSepExt`,
  `Papers.«arxiv-2110.15913».isSelfAdjoint_slCoupledExt`,
  `Papers.«arxiv-2110.15913».eq_slSepExt_or_slCoupledExt_of_isSelfAdjoint`,
  `Papers.«arxiv-2110.15913».slSepExt_ne_slCoupledExt`,
  `Papers.«arxiv-2110.15913».eq_of_slSepExt_eq`,
  `Papers.«arxiv-2110.15913».eq_of_slCoupledExt_eq`: separated (`[0, π)²`) and coupled
  (`[0, π) × SL(2, ℝ)`) self-adjoint extensions, exhaustiveness, exclusivity, and uniqueness.
* `Papers.«arxiv-2110.15913».slOneLCExt`,
  `Papers.«arxiv-2110.15913».isSelfAdjoint_slOneLCExt`,
  `Papers.«arxiv-2110.15913».eq_slOneLCExt_of_isSelfAdjoint`,
  `Papers.«arxiv-2110.15913».eq_of_slOneLCExt_eq`,
  `Papers.«arxiv-2110.15913».existsUnique_slOneLCExt_of_isSelfAdjoint`: left-LC / right-LP
  self-adjoint extensions parametrized uniquely by `γ ∈ [0, π)`.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Section 2 (lines 585–626,
  Theorem 2.8 `\label{t2.8}`, `\label{2.11}`, `\label{2.12}`) and Section 4 (lines 966–981,
  `\label{4.1}`, `(980)`).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Function Matrix MeasureTheory Module Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap MatrixGroups NNReal Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Abstract Restriction and Lagrangian Subspace Machinery -/

section RestrictionMachinery

variable {a b : EReal} {p q r : ℝ → ℝ}

private lemma le_adjoint_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S T : H →ₗ.[ℂ] H} (hd : Dense (S.domain : Set H)) (hST : S ≤ T) :
    T† ≤ S† := by
  have hT_dense : Dense (T.domain : Set H) := hd.mono hST.1
  refine LinearPMap.IsFormalAdjoint.le_adjoint hd fun x y ↦ ?_
  have h1 := LinearPMap.adjoint_isFormalAdjoint hT_dense y ⟨x.1, hST.1 x.2⟩
  rw [← hST.2 (x := x) (y := ⟨x.1, hST.1 x.2⟩) rfl] at h1
  have hconj := congrArg conj h1
  rw [inner_conj_symm, inner_conj_symm] at hconj
  exact hconj.symm

private lemma le_slMaxOp_of_slMinOp_le_of_isSelfAdjoint {h : Hypothesis2_1 a b p q r}
    {T : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r} (hmin : slMinOp h ≤ T)
    (hsa : IsSelfAdjoint T) : T ≤ slMaxOp h := by
  have hle := le_adjoint_of_le (dense_slMinOp_domain h) hmin
  rwa [LinearPMap.isSelfAdjoint_def.mp hsa, adjoint_slMinOp h] at hle

private lemma isSelfAdjoint_iff_wronskian_of_between {h : Hypothesis2_1 a b p q r}
    {T : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r} (hmin : slMinOp h ≤ T) (hmax : T ≤ slMaxOp h) :
    IsSelfAdjoint T ↔
      ∀ g : (slMaxOp h).domain, (g : SLHilbert a b r) ∈ T.domain ↔
        ∀ f : T.domain,
          wronskianConjRight h ⟨f.1, hmax.1 f.2⟩ g -
            wronskianConjLeft h ⟨f.1, hmax.1 f.2⟩ g = 0 := by
  have hT_dense : Dense (T.domain : Set (SLHilbert a b r)) :=
    (dense_slMinOp_domain h).mono hmin.1
  have h_adj_le : T† ≤ slMaxOp h := by
    have h1 := le_adjoint_of_le (dense_slMinOp_domain h) hmin; rwa [adjoint_slMinOp h] at h1
  have h_adj_iff (g : (slMaxOp h).domain) :
      (g : SLHilbert a b r) ∈ T†.domain ↔
        ∀ f : T.domain, wronskianConjRight h ⟨f.1, hmax.1 f.2⟩ g -
          wronskianConjLeft h ⟨f.1, hmax.1 f.2⟩ g = 0 := by
    constructor
    · intro hg_adj f
      have hf_max : (f : SLHilbert a b r) ∈ (slMaxOp h).domain := hmax.1 f.2
      have hpair := LinearPMap.adjoint_isFormalAdjoint hT_dense ⟨g.1, hg_adj⟩ f
      rw [h_adj_le.2 (x := ⟨g.1, hg_adj⟩) (y := g) rfl,
        hmax.2 (x := f) (y := ⟨f.1, hf_max⟩) rfl] at hpair
      have hconj := congrArg conj hpair; rw [inner_conj_symm, inner_conj_symm] at hconj
      rw [← slMaxOp_green_formula h ⟨f.1, hf_max⟩ g, ← hconj, sub_self]
    · intro horth
      refine LinearPMap.mem_adjoint_domain_of_exists (g : SLHilbert a b r) ⟨slMaxOp h g, fun f ↦ ?_⟩
      have hgr := slMaxOp_green_formula h ⟨f.1, hmax.1 f.2⟩ g
      rw [horth f, sub_eq_zero] at hgr
      have hconj := congrArg conj hgr
      rwa [inner_conj_symm, inner_conj_symm, ← hmax.2 (x := f) (y := ⟨f.1, hmax.1 f.2⟩) rfl,
        eq_comm] at hconj
  constructor
  · intro hsa g
    have hsa' := LinearPMap.isSelfAdjoint_def.mp hsa
    exact (by nth_rw 1 [← hsa'] : (g : SLHilbert a b r) ∈ T.domain ↔ _).trans (h_adj_iff g)
  · intro hequiv
    have hdom_eq : T†.domain = T.domain := by
      ext g; exact ⟨fun hg ↦ (hequiv ⟨g, h_adj_le.1 hg⟩).mpr ((h_adj_iff _).mp hg),
        fun hg ↦ (h_adj_iff ⟨g, hmax.1 hg⟩).mpr ((hequiv _).mp hg)⟩
    rw [LinearPMap.isSelfAdjoint_def]
    exact LinearPMap.ext hdom_eq fun g hg_adj hg_T ↦
      (h_adj_le.2 (x := ⟨g, hg_adj⟩) (y := ⟨g, hmax.1 hg_T⟩) rfl).trans
        (hmax.2 (x := ⟨g, hg_T⟩) (y := ⟨g, hmax.1 hg_T⟩) rfl).symm

private lemma restrict_eq_iff_map_eq {E H : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup E] [Module ℂ E] {M : H →ₗ.[ℂ] H} (Φ : M.domain →ₗ[ℂ] E)
    {T₁ T₂ : H →ₗ.[ℂ] H} (h₁ : T₁ ≤ M) (h₂ : T₂ ≤ M)
    (hk₁ : LinearMap.ker Φ ≤ T₁.domain.comap M.domain.subtype)
    (hk₂ : LinearMap.ker Φ ≤ T₂.domain.comap M.domain.subtype) :
    T₁ = T₂ ↔
      (T₁.domain.comap M.domain.subtype).map Φ = (T₂.domain.comap M.domain.subtype).map Φ := by
  have hmem (T : H →ₗ.[ℂ] H) (hk : LinearMap.ker Φ ≤ T.domain.comap M.domain.subtype)
      (g : M.domain) : (g : H) ∈ T.domain ↔ Φ g ∈ (T.domain.comap M.domain.subtype).map Φ := by
    refine ⟨fun hg ↦ Submodule.mem_map_of_mem hg, fun ⟨f, hf, hfg⟩ ↦ ?_⟩
    have hker : g - f ∈ LinearMap.ker Φ := by rw [LinearMap.mem_ker, map_sub, hfg, sub_self]
    simpa using T.domain.add_mem (hk hker) hf
  refine ⟨fun h ↦ h ▸ rfl, fun hmap ↦ ?_⟩
  have hdom : T₁.domain = T₂.domain := by
    ext g
    exact ⟨fun hg ↦ (hmem T₂ hk₂ ⟨g, h₁.1 hg⟩).mpr (hmap ▸ (hmem T₁ hk₁ ⟨g, h₁.1 hg⟩).mp hg),
      fun hg ↦ (hmem T₁ hk₁ ⟨g, h₂.1 hg⟩).mpr (hmap.symm ▸ (hmem T₂ hk₂ ⟨g, h₂.1 hg⟩).mp hg)⟩
  exact LinearPMap.ext hdom fun g hg₁ hg₂ ↦
    (h₁.2 (x := ⟨g, hg₁⟩) (y := ⟨g, h₁.1 hg₁⟩) rfl).trans
      (h₂.2 (x := ⟨g, hg₂⟩) (y := ⟨g, h₁.1 hg₁⟩) rfl).symm

private lemma isSelfAdjoint_iff_lagrangian_of {E : Type*} [AddCommGroup E] [Module ℂ E]
    {h : Hypothesis2_1 a b p q r} (Φ : (slMaxOp h).domain →ₗ[ℂ] E) (F : E → E → ℂ)
    (hΦ : Function.Surjective Φ)
    (hker : LinearMap.ker Φ ≤ (slMinOp h).domain.comap (slMaxOp h).domain.subtype)
    (hdiff : ∀ f g : (slMaxOp h).domain,
      wronskianConjRight h f g - wronskianConjLeft h f g = F (Φ f) (Φ g))
    {T : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r} (hmin : slMinOp h ≤ T)
    (hmax : T ≤ slMaxOp h) :
    IsSelfAdjoint T ↔
      ∀ z : E, z ∈ (T.domain.comap (slMaxOp h).domain.subtype).map Φ ↔
        ∀ w ∈ (T.domain.comap (slMaxOp h).domain.subtype).map Φ, F w z = 0 := by
  let D := T.domain.comap (slMaxOp h).domain.subtype
  have hk : LinearMap.ker Φ ≤ D := fun g hg ↦ hmin.1 (hker hg)
  have hmem (g : (slMaxOp h).domain) : (g : SLHilbert a b r) ∈ T.domain ↔ Φ g ∈ D.map Φ := by
    refine ⟨fun hg ↦ Submodule.mem_map_of_mem hg, fun ⟨f, hf, hfg⟩ ↦ ?_⟩
    have hker' : g - f ∈ LinearMap.ker Φ := by rw [LinearMap.mem_ker, map_sub, hfg, sub_self]
    simpa using T.domain.add_mem (hk hker') hf
  rw [isSelfAdjoint_iff_wronskian_of_between hmin hmax]
  refine ⟨fun hsa z ↦ ?_, fun hV g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hΦ z; rw [← hmem g, hsa g]
    exact ⟨fun horth w ⟨f, hf, hw⟩ ↦ hw ▸ hdiff f g ▸ horth ⟨f.1, hf⟩,
      fun horth f ↦ (hdiff _ g).symm ▸ horth _
        (Submodule.mem_map_of_mem (show ⟨f.1, hmax.1 f.2⟩ ∈ D from f.2))⟩
  · rw [hmem g, hV (Φ g)]
    exact ⟨fun horth f ↦ (hdiff _ g).symm ▸ horth _
        (Submodule.mem_map_of_mem (show ⟨f.1, hmax.1 f.2⟩ ∈ D from f.2)),
      fun horth w ⟨f, hf, hw⟩ ↦ hw ▸ hdiff f g ▸ horth ⟨f.1, hf⟩⟩

private def slRestrictDom (h : Hypothesis2_1 a b p q r) (D : Submodule ℂ (slMaxOp h).domain) :
    SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r where
  domain := D.map (slMaxOp h).domain.subtype
  toFun := (slMaxOp h).toFun.comp (Submodule.inclusion (@Submodule.map_subtype_le _ _ _ _ _ _ D))

private lemma mem_slRestrictDom_iff (h : Hypothesis2_1 a b p q r)
    (D : Submodule ℂ (slMaxOp h).domain) (g : SLHilbert a b r) :
    g ∈ (slRestrictDom h D).domain ↔ ∃ hg : g ∈ (slMaxOp h).domain, ⟨g, hg⟩ ∈ D := by
  change g ∈ D.map (slMaxOp h).domain.subtype ↔ _
  simp only [Submodule.mem_map, Submodule.subtype_apply, Subtype.exists, exists_and_right,
    exists_eq_right]

private lemma slRestrictDom_le_slMaxOp (h : Hypothesis2_1 a b p q r)
    (D : Submodule ℂ (slMaxOp h).domain) : slRestrictDom h D ≤ slMaxOp h :=
  ⟨@Submodule.map_subtype_le _ _ _ _ _ _ D, fun _ _ hxy ↦ congrArg (slMaxOp h) (Subtype.ext hxy)⟩

private lemma slMinOp_le_slRestrictDom {h : Hypothesis2_1 a b p q r}
    {D : Submodule ℂ (slMaxOp h).domain}
    (hD : ∀ g ∈ (slMinOp h).domain, ∃ hg : g ∈ (slMaxOp h).domain, ⟨g, hg⟩ ∈ D) :
    slMinOp h ≤ slRestrictDom h D := by
  refine ⟨fun g hg ↦ (mem_slRestrictDom_iff h D g).mpr (hD g hg), fun x y hxy ↦ ?_⟩
  have hx := (slMinOp_le_slMaxOp h).2 (x := x) (y := ⟨x.1, (slMinOp_le_slMaxOp h).1 x.2⟩) rfl
  have hy := (slRestrictDom_le_slMaxOp h D).2 (x := y)
    (y := ⟨y.1, (slRestrictDom_le_slMaxOp h D).1 y.2⟩) rfl
  rw [hx, hy]; exact congrArg (slMaxOp h) (Subtype.ext hxy)

end RestrictionMachinery

/-! ### 2. Separated and Coupled Self-Adjoint Extensions in the Two-LC Case -/

section TwoLimitCircleExtensions

variable {a b : EReal} {p q r : ℝ → ℝ}

private def bcMap4 (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) :
    (slMaxOp h).domain →ₗ[ℂ] (ℂ × ℂ) × (ℂ × ℂ) where
  toFun g := ((bcVal1Left h v₂ g, bcVal2Left h v₁ g), (bcVal1Right h v₂ g, bcVal2Right h v₁ g))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def sesqForm2 (x y : ℂ × ℂ) : ℂ := conj x.1 * y.2 - conj x.2 * y.1
private def sesqForm4 (x y : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ := sesqForm2 x.2 y.2 - sesqForm2 x.1 y.1

private lemma ker_bcMap4_eq_min {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) :
    LinearMap.ker (bcMap4 h v₁ v₂) = (slMinOp h).domain.comap (slMaxOp h).domain.subtype := by
  ext g
  simp only [LinearMap.mem_ker, bcMap4, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply, mem_slMinOp_domain_iff_bcVal_eq_zero_of_mem hv]
  tauto

private lemma isSelfAdjoint_iff_lagrangian4 {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂)
    {T : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r} (hmin : slMinOp h ≤ T) (hmax : T ≤ slMaxOp h) :
    IsSelfAdjoint T ↔
      ∀ z, z ∈ (T.domain.comap (slMaxOp h).domain.subtype).map (bcMap4 h v₁ v₂) ↔
        ∀ w ∈ (T.domain.comap (slMaxOp h).domain.subtype).map (bcMap4 h v₁ v₂),
          sesqForm4 w z = 0 :=
  isSelfAdjoint_iff_lagrangian_of (bcMap4 h v₁ v₂) sesqForm4
    (fun ⟨⟨α₁, α₂⟩, ⟨β₁, β₂⟩⟩ ↦ by
      obtain ⟨g, h1, h2, h3, h4⟩ := surjective_bcVal_four hv α₁ α₂ β₁ β₂
      exact ⟨g, Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)⟩)
    (ker_bcMap4_eq_min hv).le
    (fun f g ↦ by rw [wronskianConjRight_eq_bcVal hv f g, wronskianConjLeft_eq_bcVal hv f g]; rfl)
    hmin hmax

private def slSepCond_linear (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (γ δ : ℝ) : (slMaxOp h).domain →ₗ[ℂ] ℂ × ℂ where
  toFun g := ((Real.cos γ : ℂ) * bcVal1Left h v₂ g + (Real.sin γ : ℂ) * bcVal2Left h v₁ g,
    (Real.cos δ : ℂ) * bcVal1Right h v₂ g + (Real.sin δ : ℂ) * bcVal2Right h v₁ g)
  map_add' _ _ := Prod.ext (by simp; ring) (by simp; ring)
  map_smul' _ _ := Prod.ext (by simp; ring) (by simp; ring)

/-- Self-adjoint extension `T_{γ,δ}` of `T_min` with separated boundary conditions
`cos(γ) g̃₁(a) + sin(γ) g̃₂(a) = 0` and `cos(δ) g̃₁(b) + sin(δ) g̃₂(b) = 0`. -/
def slSepExt (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (γ δ : ℝ) :
    SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r :=
  slRestrictDom h (LinearMap.ker (slSepCond_linear h v₁ v₂ γ δ))

/-- Domain inclusion `(slSepExt h v₁ v₂ γ δ).domain ≤ (slMaxOp h).domain`. -/
theorem slSepExt_domain_le (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (γ δ : ℝ) : (slSepExt h v₁ v₂ γ δ).domain ≤ (slMaxOp h).domain :=
  (slRestrictDom_le_slMaxOp h _).1

/-- Operator inclusion `T_{γ,δ} ≤ T_max`. -/
theorem slSepExt_le_slMaxOp (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (γ δ : ℝ) : slSepExt h v₁ v₂ γ δ ≤ slMaxOp h := slRestrictDom_le_slMaxOp h _

/-- Action `T_{γ,δ} g = T_max g` for `g ∈ dom(T_{γ,δ})`. -/
theorem slSepExt_apply_eq (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (γ δ : ℝ) (g : (slSepExt h v₁ v₂ γ δ).domain) :
    slSepExt h v₁ v₂ γ δ g =
      slMaxOp h ⟨(g : SLHilbert a b r), slSepExt_domain_le h v₁ v₂ γ δ g.2⟩ :=
  (slSepExt_le_slMaxOp h v₁ v₂ γ δ).2 (x := g)
    (y := ⟨g.1, slSepExt_domain_le h v₁ v₂ γ δ g.2⟩) rfl

/-- Domain membership characterization for `T_{γ,δ}` on `dom(T_max)`. -/
@[simp, grind =] theorem mem_slSepExt_domain_of_mem (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) (γ δ : ℝ) (g : (slMaxOp h).domain) :
    (g : SLHilbert a b r) ∈ (slSepExt h v₁ v₂ γ δ).domain ↔
      (Real.cos γ : ℂ) * bcVal1Left h v₂ g + (Real.sin γ : ℂ) * bcVal2Left h v₁ g = 0 ∧
        (Real.cos δ : ℂ) * bcVal1Right h v₂ g + (Real.sin δ : ℂ) * bcVal2Right h v₁ g = 0 := by
  change (g : SLHilbert a b r) ∈ (slRestrictDom h _).domain ↔ _
  rw [mem_slRestrictDom_iff]
  simp only [LinearMap.mem_ker, slSepCond_linear, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk_eq_zero]
  exact ⟨fun ⟨_, hbc⟩ ↦ hbc, fun hbc ↦ ⟨g.2, hbc⟩⟩

/-- Domain membership characterization for `T_{γ,δ}`. -/
theorem mem_slSepExt_domain_iff (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (γ δ : ℝ) (g : SLHilbert a b r) :
    g ∈ (slSepExt h v₁ v₂ γ δ).domain ↔
      ∃ hg : g ∈ (slMaxOp h).domain,
        (Real.cos γ : ℂ) * bcVal1Left h v₂ ⟨g, hg⟩ +
            (Real.sin γ : ℂ) * bcVal2Left h v₁ ⟨g, hg⟩ = 0 ∧
          (Real.cos δ : ℂ) * bcVal1Right h v₂ ⟨g, hg⟩ +
            (Real.sin δ : ℂ) * bcVal2Right h v₁ ⟨g, hg⟩ = 0 := by
  change g ∈ (slRestrictDom h _).domain ↔ _; rw [mem_slRestrictDom_iff]
  simp only [LinearMap.mem_ker, slSepCond_linear, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk_eq_zero]

/-- Dirichlet separated case `γ = δ = 0`: `g ∈ dom(T_{0,0})` iff `g̃₁(a) = g̃₁(b) = 0`. -/
theorem mem_slSepExt_zero_domain_of_mem (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) (g : (slMaxOp h).domain) :
    (g : SLHilbert a b r) ∈ (slSepExt h v₁ v₂ 0 0).domain ↔
      bcVal1Left h v₂ g = 0 ∧ bcVal1Right h v₂ g = 0 := by simp [mem_slSepExt_domain_of_mem]

private def slCoupledCond_linear (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (φ : ℝ) (R : SL(2, ℝ)) : (slMaxOp h).domain →ₗ[ℂ] ℂ × ℂ where
  toFun g := (bcVal1Right h v₂ g - Complex.exp (I * φ) *
      ((R 0 0 : ℂ) * bcVal1Left h v₂ g + (R 0 1 : ℂ) * bcVal2Left h v₁ g),
    bcVal2Right h v₁ g - Complex.exp (I * φ) *
      ((R 1 0 : ℂ) * bcVal1Left h v₂ g + (R 1 1 : ℂ) * bcVal2Left h v₁ g))
  map_add' _ _ := Prod.ext (by simp; ring) (by simp; ring)
  map_smul' _ _ := Prod.ext (by simp; ring) (by simp; ring)

/-- Self-adjoint extension `T_{φ,R}` of `T_min` with coupled boundary conditions
`(g̃₁(b), g̃₂(b))ᵀ = e^{iφ} R (g̃₁(a), g̃₂(a))ᵀ` for `R ∈ SL(2, ℝ)`. -/
def slCoupledExt (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (φ : ℝ) (R : SL(2, ℝ)) : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r :=
  slRestrictDom h (LinearMap.ker (slCoupledCond_linear h v₁ v₂ φ R))

/-- Domain inclusion `(slCoupledExt h v₁ v₂ φ R).domain ≤ (slMaxOp h).domain`. -/
theorem slCoupledExt_domain_le (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (φ : ℝ) (R : SL(2, ℝ)) : (slCoupledExt h v₁ v₂ φ R).domain ≤ (slMaxOp h).domain :=
  (slRestrictDom_le_slMaxOp h _).1

/-- Operator inclusion `T_{φ,R} ≤ T_max`. -/
theorem slCoupledExt_le_slMaxOp (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (φ : ℝ) (R : SL(2, ℝ)) : slCoupledExt h v₁ v₂ φ R ≤ slMaxOp h := slRestrictDom_le_slMaxOp h _

/-- Action `T_{φ,R} g = T_max g` for `g ∈ dom(T_{φ,R})`. -/
theorem slCoupledExt_apply_eq (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (φ : ℝ) (R : SL(2, ℝ)) (g : (slCoupledExt h v₁ v₂ φ R).domain) :
    slCoupledExt h v₁ v₂ φ R g =
      slMaxOp h ⟨(g : SLHilbert a b r), slCoupledExt_domain_le h v₁ v₂ φ R g.2⟩ :=
  (slCoupledExt_le_slMaxOp h v₁ v₂ φ R).2 (x := g)
    (y := ⟨g.1, slCoupledExt_domain_le h v₁ v₂ φ R g.2⟩) rfl

/-- Domain membership characterization for `T_{φ,R}` on `dom(T_max)`. -/
@[simp, grind =] theorem mem_slCoupledExt_domain_of_mem (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) (φ : ℝ) (R : SL(2, ℝ)) (g : (slMaxOp h).domain) :
    (g : SLHilbert a b r) ∈ (slCoupledExt h v₁ v₂ φ R).domain ↔
      bcVal1Right h v₂ g = Complex.exp (I * φ) *
          ((R 0 0 : ℂ) * bcVal1Left h v₂ g + (R 0 1 : ℂ) * bcVal2Left h v₁ g) ∧
        bcVal2Right h v₁ g = Complex.exp (I * φ) *
          ((R 1 0 : ℂ) * bcVal1Left h v₂ g + (R 1 1 : ℂ) * bcVal2Left h v₁ g) := by
  change (g : SLHilbert a b r) ∈ (slRestrictDom h _).domain ↔ _
  rw [mem_slRestrictDom_iff]
  simp only [LinearMap.mem_ker, slCoupledCond_linear, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk_eq_zero, sub_eq_zero]
  exact ⟨fun ⟨_, hbc⟩ ↦ hbc, fun hbc ↦ ⟨g.2, hbc⟩⟩

/-- Domain membership characterization for `T_{φ,R}`. -/
theorem mem_slCoupledExt_domain_iff (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) (φ : ℝ) (R : SL(2, ℝ)) (g : SLHilbert a b r) :
    g ∈ (slCoupledExt h v₁ v₂ φ R).domain ↔
      ∃ hg : g ∈ (slMaxOp h).domain,
        bcVal1Right h v₂ ⟨g, hg⟩ = Complex.exp (I * φ) *
            ((R 0 0 : ℂ) * bcVal1Left h v₂ ⟨g, hg⟩ + (R 0 1 : ℂ) * bcVal2Left h v₁ ⟨g, hg⟩) ∧
          bcVal2Right h v₁ ⟨g, hg⟩ = Complex.exp (I * φ) *
            ((R 1 0 : ℂ) * bcVal1Left h v₂ ⟨g, hg⟩ + (R 1 1 : ℂ) * bcVal2Left h v₁ ⟨g, hg⟩) := by
  change g ∈ (slRestrictDom h _).domain ↔ _; rw [mem_slRestrictDom_iff]
  simp only [LinearMap.mem_ker, slCoupledCond_linear, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk_eq_zero, sub_eq_zero]

/-- Matrix-vector (`Matrix.mulVec`) domain characterization for `T_{φ,R}` on `dom(T_max)`. -/
theorem mem_slCoupledExt_domain_of_mem_mulVec (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) (φ : ℝ) (R : SL(2, ℝ)) (g : (slMaxOp h).domain) :
    (g : SLHilbert a b r) ∈ (slCoupledExt h v₁ v₂ φ R).domain ↔
      ![bcVal1Right h v₂ g, bcVal2Right h v₁ g] = Complex.exp (I * φ) •
        ((R : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec
          ![bcVal1Left h v₂ g, bcVal2Left h v₁ g] := by
  rw [mem_slCoupledExt_domain_of_mem]
  simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.map_apply, dotProduct, Fin.sum_univ_two,
    Fin.isValue]

/-- Matrix-vector (`Matrix.mulVec`) domain characterization for `T_{φ,R}`. -/
theorem mem_slCoupledExt_domain_iff_mulVec (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) (φ : ℝ) (R : SL(2, ℝ)) (g : SLHilbert a b r) :
    g ∈ (slCoupledExt h v₁ v₂ φ R).domain ↔
      ∃ hg : g ∈ (slMaxOp h).domain,
        ![bcVal1Right h v₂ ⟨g, hg⟩, bcVal2Right h v₁ ⟨g, hg⟩] = Complex.exp (I * φ) •
          ((R : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec
            ![bcVal1Left h v₂ ⟨g, hg⟩, bcVal2Left h v₁ ⟨g, hg⟩] :=
  ⟨fun hg ↦ ⟨slCoupledExt_domain_le h v₁ v₂ φ R hg,
      (mem_slCoupledExt_domain_of_mem_mulVec h v₁ v₂ φ R _).mp hg⟩,
    fun ⟨hg, hmv⟩ ↦ (mem_slCoupledExt_domain_of_mem_mulVec h v₁ v₂ φ R ⟨g, hg⟩).mpr hmv⟩

/-- Operator inclusion `T_min ≤ T_{γ,δ}`. -/
theorem slMinOp_le_slSepExt {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) (γ δ : ℝ) : slMinOp h ≤ slSepExt h v₁ v₂ γ δ :=
  slMinOp_le_slRestrictDom fun g hg_min ↦ by
    obtain ⟨hg, h1, h2, h3, h4⟩ := (mem_slMinOp_domain_iff_bcVal_eq_zero hv g).mp hg_min
    exact ⟨hg, by simp [slSepCond_linear, h1, h2, h3, h4]⟩

/-- Operator inclusion `T_min ≤ T_{φ,R}`. -/
theorem slMinOp_le_slCoupledExt {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) (φ : ℝ) (R : SL(2, ℝ)) :
    slMinOp h ≤ slCoupledExt h v₁ v₂ φ R :=
  slMinOp_le_slRestrictDom fun g hg_min ↦ by
    obtain ⟨hg, h1, h2, h3, h4⟩ := (mem_slMinOp_domain_iff_bcVal_eq_zero hv g).mp hg_min
    exact ⟨hg, by simp [slCoupledCond_linear, h1, h2, h3, h4]⟩

private lemma sesqForm2_line_eq_zero {γ : ℝ} {x y : ℂ × ℂ}
    (hx : (Real.cos γ : ℂ) * x.1 + (Real.sin γ : ℂ) * x.2 = 0)
    (hy : (Real.cos γ : ℂ) * y.1 + (Real.sin γ : ℂ) * y.2 = 0) : sesqForm2 x y = 0 := by
  have hcx := congrArg conj hx; simp only [map_add, map_mul, Complex.conj_ofReal, map_zero] at hcx
  have hcos : (Real.cos γ : ℂ) * sesqForm2 x y = 0 := by
    change (Real.cos γ : ℂ) * (conj x.1 * y.2 - conj x.2 * y.1) = 0
    linear_combination y.2 * hcx - conj x.2 * hy
  have hsin : (Real.sin γ : ℂ) * sesqForm2 x y = 0 := by
    change (Real.sin γ : ℂ) * (conj x.1 * y.2 - conj x.2 * y.1) = 0
    linear_combination conj x.1 * hy - y.1 * hcx
  have h1 : (Real.cos γ : ℂ) ^ 2 + (Real.sin γ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq γ
  calc sesqForm2 x y = ((Real.cos γ : ℂ) ^ 2 + (Real.sin γ : ℂ) ^ 2) * sesqForm2 x y := by
        rw [h1, one_mul]
    _ = (Real.cos γ : ℂ) * ((Real.cos γ : ℂ) * sesqForm2 x y) +
          (Real.sin γ : ℂ) * ((Real.sin γ : ℂ) * sesqForm2 x y) := by ring
    _ = 0 := by rw [hcos, hsin, mul_zero, mul_zero, add_zero]

private lemma proj_unit_vec_eq {γ : ℝ} {x : ℂ × ℂ}
    (hx : (Real.cos γ : ℂ) * x.1 + (Real.sin γ : ℂ) * x.2 = 0) :
    x = ((-Real.sin γ : ℂ) * x.1 + (Real.cos γ : ℂ) * x.2) •
      ((-Real.sin γ : ℂ), (Real.cos γ : ℂ)) := by
  have h1 : (Real.cos γ : ℂ) ^ 2 + (Real.sin γ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq γ
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]; linear_combination -x.1 * h1 + (Real.cos γ : ℂ) * hx
  · simp only [Prod.smul_snd, smul_eq_mul]; linear_combination -x.2 * h1 + (Real.sin γ : ℂ) * hx

private lemma exp_I_mul_real_conj_mul (φ : ℝ) :
    conj (Complex.exp (I * φ)) * Complex.exp (I * φ) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]; simp

private lemma map_bcMap4_slRestrictDom {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂)
    {D : Submodule ℂ (slMaxOp h).domain} {P : (ℂ × ℂ) × (ℂ × ℂ) → Prop}
    (hD : ∀ g : (slMaxOp h).domain, g ∈ D ↔ P (bcMap4 h v₁ v₂ g)) (x : (ℂ × ℂ) × (ℂ × ℂ)) :
    x ∈ ((slRestrictDom h D).domain.comap (slMaxOp h).domain.subtype).map (bcMap4 h v₁ v₂) ↔
      P x := by
  constructor
  · rintro ⟨g, hg, rfl⟩; exact (hD g).mp (by simpa [mem_slRestrictDom_iff] using hg)
  · intro hx
    obtain ⟨g, h1, h2, h3, h4⟩ := surjective_bcVal_four hv x.1.1 x.1.2 x.2.1 x.2.2
    have hgx : bcMap4 h v₁ v₂ g = x := Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
    refine ⟨g, ?_, hgx⟩; change (g : SLHilbert a b r) ∈ (slRestrictDom h D).domain
    rw [mem_slRestrictDom_iff]; exact ⟨g.2, (hD g).mpr (hgx ▸ hx)⟩

private lemma map_bcMap4_slSepExt {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) (γ δ : ℝ) (x : (ℂ × ℂ) × (ℂ × ℂ)) :
    x ∈ ((slSepExt h v₁ v₂ γ δ).domain.comap (slMaxOp h).domain.subtype).map (bcMap4 h v₁ v₂) ↔
      (Real.cos γ : ℂ) * x.1.1 + (Real.sin γ : ℂ) * x.1.2 = 0 ∧
        (Real.cos δ : ℂ) * x.2.1 + (Real.sin δ : ℂ) * x.2.2 = 0 :=
  map_bcMap4_slRestrictDom hv (D := LinearMap.ker (slSepCond_linear h v₁ v₂ γ δ))
    (P := fun x ↦ (Real.cos γ : ℂ) * x.1.1 + (Real.sin γ : ℂ) * x.1.2 = 0 ∧
      (Real.cos δ : ℂ) * x.2.1 + (Real.sin δ : ℂ) * x.2.2 = 0)
    (fun _ ↦ by
      simp only [LinearMap.mem_ker, slSepCond_linear, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.mk_eq_zero]; rfl) x

private lemma map_bcMap4_slCoupledExt {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) (φ : ℝ) (R : SL(2, ℝ)) (x : (ℂ × ℂ) × (ℂ × ℂ)) :
    x ∈ ((slCoupledExt h v₁ v₂ φ R).domain.comap (slMaxOp h).domain.subtype).map (bcMap4 h v₁ v₂) ↔
      x.2.1 = Complex.exp (I * φ) * ((R 0 0 : ℂ) * x.1.1 + (R 0 1 : ℂ) * x.1.2) ∧
        x.2.2 = Complex.exp (I * φ) * ((R 1 0 : ℂ) * x.1.1 + (R 1 1 : ℂ) * x.1.2) :=
  map_bcMap4_slRestrictDom hv (D := LinearMap.ker (slCoupledCond_linear h v₁ v₂ φ R))
    (P := fun x ↦ x.2.1 = Complex.exp (I * φ) * ((R 0 0 : ℂ) * x.1.1 + (R 0 1 : ℂ) * x.1.2) ∧
      x.2.2 = Complex.exp (I * φ) * ((R 1 0 : ℂ) * x.1.1 + (R 1 1 : ℂ) * x.1.2))
    (fun _ ↦ by
      simp only [LinearMap.mem_ker, slCoupledCond_linear, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.mk_eq_zero, sub_eq_zero]; rfl) x

/-- Self-adjointness of separated extensions `T_{γ,δ}` for all `γ, δ : ℝ`. -/
theorem isSelfAdjoint_slSepExt {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) (γ δ : ℝ) :
    IsSelfAdjoint (slSepExt h v₁ v₂ γ δ) := by
  rw [isSelfAdjoint_iff_lagrangian4 hv (slMinOp_le_slSepExt hv γ δ)
    (slSepExt_le_slMaxOp h v₁ v₂ γ δ)]
  intro z; simp only [map_bcMap4_slSepExt hv γ δ]
  constructor
  · rintro ⟨hzL, hzR⟩ w ⟨hwL, hwR⟩
    rw [sesqForm4, sesqForm2_line_eq_zero hwR hzR, sesqForm2_line_eq_zero hwL hzL, sub_self]
  · intro horth
    have h1 := horth ((-Real.sin γ, Real.cos γ), (0, 0)) ⟨by ring, by ring⟩
    have h2 := horth ((0, 0), (-Real.sin δ, Real.cos δ)) ⟨by ring, by ring⟩
    simp only [sesqForm4, sesqForm2, map_zero, zero_mul, sub_self, map_neg, Complex.conj_ofReal,
      zero_sub, sub_zero, neg_eq_zero] at h1 h2
    exact ⟨by linear_combination -h1, by linear_combination -h2⟩

private lemma sesqForm2_coupled_eq {φ : ℝ} (R : SL(2, ℝ)) (u' u : ℂ × ℂ) :
    sesqForm2
      (Complex.exp (I * φ) * ((R 0 0 : ℂ) * u'.1 + (R 0 1 : ℂ) * u'.2),
        Complex.exp (I * φ) * ((R 1 0 : ℂ) * u'.1 + (R 1 1 : ℂ) * u'.2))
      (Complex.exp (I * φ) * ((R 0 0 : ℂ) * u.1 + (R 0 1 : ℂ) * u.2),
        Complex.exp (I * φ) * ((R 1 0 : ℂ) * u.1 + (R 1 1 : ℂ) * u.2)) = sesqForm2 u' u := by
  have hdet : (R 0 0 : ℂ) * (R 1 1 : ℂ) - (R 0 1 : ℂ) * (R 1 0 : ℂ) = 1 := by
    have hd : (R : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := R.det_coe
    rw [Matrix.det_fin_two] at hd; exact_mod_cast hd
  have hexp := exp_I_mul_real_conj_mul φ
  simp only [sesqForm2, map_mul, map_add, Complex.conj_ofReal]
  calc _ = (conj (Complex.exp (I * φ)) * Complex.exp (I * φ)) *
          ((R 0 0 : ℂ) * (R 1 1 : ℂ) - (R 0 1 : ℂ) * (R 1 0 : ℂ)) *
          (conj u'.1 * u.2 - conj u'.2 * u.1) := by ring
    _ = sesqForm2 u' u := by rw [hexp, hdet, one_mul, one_mul]; rfl

/-- Self-adjointness of coupled extensions `T_{φ,R}` for all `φ : ℝ` and `R ∈ SL(2, ℝ)`. -/
theorem isSelfAdjoint_slCoupledExt {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) (φ : ℝ) (R : SL(2, ℝ)) :
    IsSelfAdjoint (slCoupledExt h v₁ v₂ φ R) := by
  rw [isSelfAdjoint_iff_lagrangian4 hv (slMinOp_le_slCoupledExt hv φ R)
    (slCoupledExt_le_slMaxOp h v₁ v₂ φ R)]
  let M (u : ℂ × ℂ) : ℂ × ℂ :=
    (Complex.exp (I * φ) * ((R 0 0 : ℂ) * u.1 + (R 0 1 : ℂ) * u.2),
      Complex.exp (I * φ) * ((R 1 0 : ℂ) * u.1 + (R 1 1 : ℂ) * u.2))
  have hmap (x : (ℂ × ℂ) × (ℂ × ℂ)) :
      x ∈ ((slCoupledExt h v₁ v₂ φ R).domain.comap (slMaxOp h).domain.subtype).map
        (bcMap4 h v₁ v₂) ↔ x.2 = M x.1 := by
    rw [map_bcMap4_slCoupledExt hv φ R x, Prod.ext_iff]
  intro z; simp only [hmap z]
  constructor
  · intro hz w hw; rw [sesqForm4, (hmap w).mp hw, hz, sesqForm2_coupled_eq R w.1 z.1, sub_self]
  · intro horth
    have hdet : (R 0 0 : ℂ) * (R 1 1 : ℂ) - (R 0 1 : ℂ) * (R 1 0 : ℂ) = 1 := by
      have hd : (R : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := R.det_coe
      rw [Matrix.det_fin_two] at hd; exact_mod_cast hd
    let em := Complex.exp (-I * φ)
    have hem : Complex.exp (I * φ) * em = 1 := by dsimp only [em]; rw [← Complex.exp_add]; simp
    have testVec (w₁ w₂ : ℂ) : M (em * ((R 1 1 : ℂ) * w₁ - (R 0 1 : ℂ) * w₂),
        em * (-(R 1 0 : ℂ) * w₁ + (R 0 0 : ℂ) * w₂)) = (w₁, w₂) := by
      dsimp only [M]; apply Prod.ext
      · calc _ = (Complex.exp (I * φ) * em) *
              (((R 0 0 : ℂ) * (R 1 1 : ℂ) - (R 0 1 : ℂ) * (R 1 0 : ℂ)) * w₁) := by ring
          _ = w₁ := by rw [hem, hdet, one_mul, one_mul]
      · calc _ = (Complex.exp (I * φ) * em) *
              (((R 0 0 : ℂ) * (R 1 1 : ℂ) - (R 0 1 : ℂ) * (R 1 0 : ℂ)) * w₂) := by ring
          _ = w₂ := by rw [hem, hdet, one_mul, one_mul]
    have test (w₁ w₂ : ℂ) : sesqForm2 (w₁, w₂) (z.2.1 - (M z.1).1, z.2.2 - (M z.1).2) = 0 := by
      let u : ℂ × ℂ := (em * ((R 1 1 : ℂ) * w₁ - (R 0 1 : ℂ) * w₂),
        em * (-(R 1 0 : ℂ) * w₁ + (R 0 0 : ℂ) * w₂))
      have h0 := horth (u, M u) ((hmap (u, M u)).mpr rfl)
      change sesqForm2 (M u) z.2 - sesqForm2 u z.1 = 0 at h0
      rw [← sesqForm2_coupled_eq R u z.1] at h0
      change sesqForm2 (M u) z.2 - sesqForm2 (M u) (M z.1) = 0 at h0
      rw [testVec w₁ w₂] at h0; simp only [sesqForm2] at h0 ⊢; linear_combination h0
    have ht1 := test 1 0; have ht2 := test 0 1
    simp only [sesqForm2, map_one, map_zero, one_mul, zero_mul, sub_zero, zero_sub, neg_eq_zero]
      at ht1 ht2
    exact Prod.ext (sub_eq_zero.mp ht2) (sub_eq_zero.mp ht1)

private def toEuclid4 : ((ℂ × ℂ) × (ℂ × ℂ)) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 4) where
  toFun x := WithLp.toLp 2 fun i ↦ match i with | 0 => x.1.1 | 1 => x.1.2 | 2 => x.2.1 | 3 => x.2.2
  invFun y := ((y 0, y 1), (y 2, y 3))
  left_inv _ := rfl
  right_inv y := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private def sympFlip4 : ((ℂ × ℂ) × (ℂ × ℂ)) ≃ₗ[ℂ] ((ℂ × ℂ) × (ℂ × ℂ)) where
  toFun x := ((x.1.2, -x.1.1), (-x.2.2, x.2.1))
  invFun y := ((-y.1.2, y.1.1), (y.2.2, -y.2.1))
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> simp

private lemma inner_toEuclid4_sympFlip4 (x y : (ℂ × ℂ) × (ℂ × ℂ)) :
    ⟪toEuclid4 (sympFlip4 x), toEuclid4 y⟫_ℂ = sesqForm4 x y := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp only [RCLike.inner_apply]
  dsimp [toEuclid4, sympFlip4, sesqForm4, sesqForm2]; simp only [map_neg]; ring

private lemma finrank_eq_two_of_lagrangian4 {V : Submodule ℂ ((ℂ × ℂ) × (ℂ × ℂ))}
    (hV : ∀ y, y ∈ V ↔ ∀ x ∈ V, sesqForm4 x y = 0) : Module.finrank ℂ V = 2 := by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) := V.map toEuclid4.toLinearMap
  let W' : Submodule ℂ (EuclideanSpace ℂ (Fin 4)) :=
    (V.map sympFlip4.toLinearMap).map toEuclid4.toLinearMap
  have hW_orth : W = W'ᗮ := by
    ext z; rw [Submodule.mem_orthogonal]; have hz := toEuclid4.apply_symm_apply z
    change z ∈ W ↔ ∀ w ∈ W', ⟪w, z⟫_ℂ = 0
    constructor
    · rintro ⟨v, hv, rfl⟩ w ⟨u, ⟨x, hx, rfl⟩, rfl⟩
      simpa only [LinearEquiv.coe_coe, inner_toEuclid4_sympFlip4] using (hV v).mp hv x hx
    · intro horth; refine ⟨toEuclid4.symm z, (hV _).mpr fun x hx ↦ ?_, hz⟩
      have h0 := horth (toEuclid4 (sympFlip4 x)) ⟨sympFlip4 x, ⟨x, hx, rfl⟩, rfl⟩
      rwa [show z = toEuclid4 (toEuclid4.symm z) from hz.symm, inner_toEuclid4_sympFlip4] at h0
  have hsum := Submodule.finrank_add_finrank_orthogonal W'
  rw [finrank_euclideanSpace_fin, ← hW_orth, (toEuclid4.submoduleMap V).symm.finrank_eq,
    ((toEuclid4.submoduleMap (V.map sympFlip4.toLinearMap)).symm.finrank_eq).trans
      (sympFlip4.submoduleMap V).symm.finrank_eq] at hsum; omega

private lemma real_ray_of_sesqForm2_self {z : ℂ × ℂ} (hz : z ≠ 0) (hzz : sesqForm2 z z = 0) :
    ∃ γ ∈ Set.Ico 0 Real.pi,
      ∃ c : ℂ, c ≠ 0 ∧ z = c • ((-Real.sin γ : ℂ), (Real.cos γ : ℂ)) := by
  have hz_eq : conj z.1 * z.2 = conj z.2 * z.1 := sub_eq_zero.mp hzz
  have hex_real : ∃ c : ℂ, c ≠ 0 ∧ (c * z.1).im = 0 ∧ (c * z.2).im = 0 := by
    by_cases h1 : z.1 = 0
    · have h2 : z.2 ≠ 0 := fun h2 ↦ hz (Prod.ext h1 h2)
      exact ⟨conj z.2, by simp [h2], by simp [h1],
        by rw [← Complex.conj_eq_iff_im, map_mul, Complex.conj_conj, mul_comm]⟩
    · exact ⟨conj z.1, by simp [h1],
        by rw [← Complex.conj_eq_iff_im, map_mul, Complex.conj_conj, mul_comm],
        by rw [← Complex.conj_eq_iff_im, map_mul, Complex.conj_conj]; linear_combination -hz_eq⟩
  obtain ⟨c, hc, him1, him2⟩ := hex_real
  let x₀ : ℝ := (c * z.1).re; let y₀ : ℝ := (c * z.2).re
  have hcx : (c * z.1 : ℂ) = x₀ := Complex.ext rfl (by simp [him1])
  have hcy : (c * z.2 : ℂ) = y₀ := Complex.ext rfl (by simp [him2])
  let w : ℂ := (y₀ : ℂ) - I * (x₀ : ℂ)
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hre : y₀ = 0 := by simpa [w] using congrArg Complex.re hw0
    have him : -x₀ = 0 := by simpa [w] using congrArg Complex.im hw0
    exact hz (Prod.ext
      ((mul_eq_zero.mp (by rw [hcx, show x₀ = 0 by linarith, Complex.ofReal_zero])).resolve_left hc)
      ((mul_eq_zero.mp (by rw [hcy, hre, Complex.ofReal_zero])).resolve_left hc))
  let θ := w.arg; have hθ_ioc := Complex.arg_mem_Ioc w
  have hw_cos : ‖w‖ * Real.cos θ = y₀ := by
    rw [show θ = w.arg from rfl, Complex.norm_mul_cos_arg w]; simp [w]
  have hw_sin : ‖w‖ * Real.sin θ = -x₀ := by
    rw [show θ = w.arg from rfl, Complex.norm_mul_sin_arg w]; simp [w]
  have hnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  have h_from_theta : ∃ γ ∈ Set.Ico 0 Real.pi, ∃ s : ℝ, s ≠ 0 ∧
      x₀ = s * (-Real.sin γ) ∧ y₀ = s * Real.cos γ := by
    by_cases h0 : 0 ≤ θ
    · by_cases hlt : θ < Real.pi
      · exact ⟨θ, ⟨h0, hlt⟩, ‖w‖, hnorm_ne, by linarith, by linarith⟩
      · have hpi : θ = Real.pi := le_antisymm hθ_ioc.2 (not_lt.mp hlt)
        rw [hpi, Real.cos_pi] at hw_cos; rw [hpi, Real.sin_pi] at hw_sin
        exact ⟨0, ⟨le_rfl, Real.pi_pos⟩, -‖w‖, neg_ne_zero.mpr hnorm_ne,
          by simp; linarith, by simp; linarith⟩
    · refine ⟨θ + Real.pi, ⟨by linarith [hθ_ioc.1], by linarith [not_le.mp h0]⟩,
        -‖w‖, neg_ne_zero.mpr hnorm_ne, ?_, ?_⟩
      · rw [Real.sin_add_pi]; linarith
      · rw [Real.cos_add_pi]; linarith
  obtain ⟨γ, hγ, s, hs, hx₀, hy₀⟩ := h_from_theta
  refine ⟨γ, hγ, c⁻¹ * (s : ℂ), mul_ne_zero (inv_ne_zero hc) (Complex.ofReal_ne_zero.mpr hs), ?_⟩
  apply Prod.ext
  · simpa [← mul_assoc, inv_mul_cancel₀ hc] using congrArg (c⁻¹ * ·)
      (show (c * z.1 : ℂ) = (s : ℂ) * (-Real.sin γ : ℂ) by rw [hcx, hx₀]; push_cast; ring)
  · simpa [← mul_assoc, inv_mul_cancel₀ hc] using congrArg (c⁻¹ * ·)
      (show (c * z.2 : ℂ) = (s : ℂ) * (Real.cos γ : ℂ) by rw [hcy, hy₀]; push_cast; ring)

private lemma lagrangian4_coupled_of_full_proj {V : Submodule ℂ ((ℂ × ℂ) × (ℂ × ℂ))}
    (hV : ∀ y, y ∈ V ↔ ∀ x ∈ V, sesqForm4 x y = 0) (hdim : Module.finrank ℂ V = 2)
    (hproj : V.map (LinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)) = ⊤) :
    ∃ φ ∈ Set.Ico 0 Real.pi, ∃ R : SL(2, ℝ), ∀ x : (ℂ × ℂ) × (ℂ × ℂ),
      x ∈ V ↔ x.2.1 = Complex.exp (I * φ) * ((R 0 0 : ℂ) * x.1.1 + (R 0 1 : ℂ) * x.1.2) ∧
        x.2.2 = Complex.exp (I * φ) * ((R 1 0 : ℂ) * x.1.1 + (R 1 1 : ℂ) * x.1.2) := by
  let pL : V →ₗ[ℂ] ℂ × ℂ := (LinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)).comp V.subtype
  have hpL_surj : Function.Surjective pL := fun u ↦ by
    obtain ⟨⟨u', v'⟩, huv, hu'⟩ := Submodule.mem_map.mp (hproj ▸ Submodule.mem_top)
    exact ⟨⟨(u', v'), huv⟩, hu'⟩
  have hpL_inj : Function.Injective pL := by
    have hrn := pL.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hpL_surj, finrank_top, hdim, finrank_prod,
      Module.finrank_self] at hrn
    have hker0 : LinearMap.ker pL = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact LinearMap.ker_eq_bot.mp hker0
  let eL := LinearEquiv.ofBijective pL ⟨hpL_inj, hpL_surj⟩
  let M : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    ((LinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)).comp V.subtype).comp eL.symm.toLinearMap
  have hmem_graph : ∀ u : ℂ × ℂ, (u, M u) ∈ V := fun u ↦
    (Prod.ext (eL.apply_symm_apply u) rfl : (eL.symm u : (ℂ × ℂ) × (ℂ × ℂ)) = (u, M u)) ▸
      (eL.symm u).2
  have hmem_iff : ∀ x : (ℂ × ℂ) × (ℂ × ℂ), x ∈ V ↔ x.2 = M x.1 := fun ⟨u, v⟩ ↦ by
    refine ⟨fun huv ↦ ?_, fun hv ↦ by dsimp only at hv; rw [hv]; exact hmem_graph u⟩
    have hker : ⟨((0 : ℂ × ℂ), v - M u), by simpa using V.sub_mem huv (hmem_graph u)⟩ ∈
        LinearMap.ker pL := rfl
    rw [LinearMap.ker_eq_bot.mpr hpL_inj] at hker
    exact sub_eq_zero.mp (congrArg (fun t : V ↦ t.1.2) hker)
  let a := (M (1, 0)).1; let c := (M (1, 0)).2; let b := (M (0, 1)).1; let d := (M (0, 1)).2
  have hM_eq : ∀ u : ℂ × ℂ, M u = (a * u.1 + b * u.2, c * u.1 + d * u.2) := fun ⟨u₁, u₂⟩ ↦ by
    have hu : (u₁, u₂) = u₁ • (1, 0) + u₂ • (0, 1) := by ext <;> simp
    rw [hu, map_add, map_smul, map_smul]; dsimp only [a, b, c, d]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring
  have h11 := (hV ((1, 0), M (1, 0))).mp (hmem_graph (1, 0)) ((1, 0), M (1, 0)) (hmem_graph (1, 0))
  have h22 := (hV ((0, 1), M (0, 1))).mp (hmem_graph (0, 1)) ((0, 1), M (0, 1)) (hmem_graph (0, 1))
  have h12 := (hV ((0, 1), M (0, 1))).mp (hmem_graph (0, 1)) ((1, 0), M (1, 0)) (hmem_graph (1, 0))
  simp only [sesqForm4, sesqForm2, map_one, map_zero, one_mul, zero_mul, sub_zero,
    sub_self] at h11 h22 h12
  have hac : conj a * c = conj c * a := sub_eq_zero.mp h11
  have hbd : conj b * d = conj d * b := sub_eq_zero.mp h22
  have hadbc : conj a * d - conj c * b = 1 := by
    dsimp only [a, b, c, d] at *; linear_combination h12
  have hadbc' : a * conj d - c * conj b = 1 := by
    simpa only [map_sub, map_mul, Complex.conj_conj, map_one] using congrArg conj hadbc
  have hac' : a * conj c = c * conj a := by
    simpa only [map_mul, Complex.conj_conj] using congrArg conj hac
  have hbd' : b * conj d = d * conj b := by
    simpa only [map_mul, Complex.conj_conj] using congrArg conj hbd
  let Δ := a * d - b * c
  have ha_Δ : a = conj a * Δ := by dsimp only [Δ]; linear_combination -a * hadbc - b * hac'
  have hc_Δ : c = conj c * Δ := by dsimp only [Δ]; linear_combination -c * hadbc + d * hac
  have hb_Δ : b = conj b * Δ := by dsimp only [Δ]; linear_combination -b * hadbc' + a * hbd'
  have hd_Δ : d = conj d * Δ := by dsimp only [Δ]; linear_combination -d * hadbc' - c * hbd
  have hΔ_norm : conj Δ * Δ = 1 := by
    calc conj Δ * Δ = conj a * (conj d * Δ) - conj c * (conj b * Δ) := by
          simp only [Δ, map_sub, map_mul]; ring
      _ = 1 := by rw [← hd_Δ, ← hb_Δ]; exact hadbc
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, mul_zero] at hΔ_norm; exact zero_ne_one hΔ_norm
  have hnormΔ : ‖Δ‖ = 1 := by
    have hsq : ‖Δ‖ ^ 2 = 1 :=
      Complex.ofReal_injective (by push_cast; rw [← Complex.conj_mul', hΔ_norm])
    nlinarith [norm_nonneg Δ]
  have hΔ_exp : Complex.exp (Δ.arg * I) = Δ := by
    have h0 := Complex.norm_mul_exp_arg_mul_I Δ; rwa [hnormΔ, Complex.ofReal_one, one_mul] at h0
  let θ := Δ.arg / 2; let φ := if 0 ≤ θ then θ else θ + Real.pi
  have harg := Complex.arg_mem_Ioc Δ
  have hφ_mem : φ ∈ Set.Ico 0 Real.pi := by
    dsimp only [φ, θ]; split_ifs with h0
    · exact ⟨h0, by linarith [harg.2, Real.pi_pos]⟩
    · exact ⟨by linarith [harg.1], by linarith [not_le.mp h0]⟩
  let u := Complex.exp (I * φ); have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hu_sq : u ^ 2 = Δ := by
    dsimp only [u, φ, θ]; split_ifs <;> rw [sq, ← Complex.exp_add]
    · rw [show I * ↑(Δ.arg / 2) + I * ↑(Δ.arg / 2) = ↑Δ.arg * I by push_cast; ring, hΔ_exp]
    · rw [show I * ↑(Δ.arg / 2 + Real.pi) + I * ↑(Δ.arg / 2 + Real.pi) =
        ↑Δ.arg * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hΔ_exp]
  have hu_conj_inv : conj u⁻¹ = u := by
    have hcu := exp_I_mul_real_conj_mul φ
    rw [inv_eq_of_mul_eq_one_right (by rwa [mul_comm]), Complex.conj_conj]
  have hreal {z : ℂ} (hz : z = conj z * Δ) : ((z * u⁻¹).re : ℂ) = z * u⁻¹ := by
    refine Complex.ext rfl ?_; symm
    rw [Complex.ofReal_im, ← Complex.conj_eq_iff_im, map_mul, hu_conj_inv]
    calc conj z * u = (conj z * u ^ 2) * u⁻¹ := by rw [sq]; field_simp
      _ = z * u⁻¹ := by rw [hu_sq, ← hz]
  let R0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (a * u⁻¹).re else (b * u⁻¹).re)
    else (if j = 0 then (c * u⁻¹).re else (d * u⁻¹).re)
  have hR0_det : R0.det = 1 := by
    rw [Matrix.det_fin_two]; apply Complex.ofReal_injective; push_cast
    change ((a * u⁻¹).re : ℂ) * (d * u⁻¹).re - ((b * u⁻¹).re : ℂ) * (c * u⁻¹).re = 1
    rw [hreal ha_Δ, hreal hb_Δ, hreal hc_Δ, hreal hd_Δ]
    calc _ = (a * d - b * c) * (u ^ 2)⁻¹ := by ring
      _ = 1 := by rw [hu_sq]; exact mul_inv_cancel₀ hΔ_ne
  have ha' : a = u * (R0 0 0 : ℂ) := by
    change a = u * ((a * u⁻¹).re : ℂ); rw [hreal ha_Δ]; field_simp
  have hb' : b = u * (R0 0 1 : ℂ) := by
    change b = u * ((b * u⁻¹).re : ℂ); rw [hreal hb_Δ]; field_simp
  have hc' : c = u * (R0 1 0 : ℂ) := by
    change c = u * ((c * u⁻¹).re : ℂ); rw [hreal hc_Δ]; field_simp
  have hd' : d = u * (R0 1 1 : ℂ) := by
    change d = u * ((d * u⁻¹).re : ℂ); rw [hreal hd_Δ]; field_simp
  refine ⟨φ, hφ_mem, ⟨R0, hR0_det⟩, fun x ↦ ?_⟩
  rw [hmem_iff, hM_eq, Prod.ext_iff]
  change (x.2.1 = a * x.1.1 + b * x.1.2 ∧ x.2.2 = c * x.1.1 + d * x.1.2) ↔ _
  rw [ha', hb', hc', hd']
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩⟩

private lemma lagrangian4_sep_of_not_full_proj {V : Submodule ℂ ((ℂ × ℂ) × (ℂ × ℂ))}
    (hV : ∀ y, y ∈ V ↔ ∀ x ∈ V, sesqForm4 x y = 0) (hdim : Module.finrank ℂ V = 2)
    (hnproj : V.map (LinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)) ≠ ⊤) :
    ∃ γ ∈ Set.Ico 0 Real.pi, ∃ δ ∈ Set.Ico 0 Real.pi, ∀ x : (ℂ × ℂ) × (ℂ × ℂ),
      x ∈ V ↔ (Real.cos γ : ℂ) * x.1.1 + (Real.sin γ : ℂ) * x.1.2 = 0 ∧
        (Real.cos δ : ℂ) * x.2.1 + (Real.sin δ : ℂ) * x.2.2 = 0 := by
  let pL : V →ₗ[ℂ] ℂ × ℂ := (LinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)).comp V.subtype
  have hrange_lt : Module.finrank ℂ (LinearMap.range pL) < 2 := by
    by_contra hge
    have htop : LinearMap.range pL = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have := (Submodule.finrank_le pL.range).trans_eq (by rw [finrank_prod, Module.finrank_self])
      have h2 : Module.finrank ℂ (ℂ × ℂ) = 2 := by rw [finrank_prod, Module.finrank_self]
      omega)
    apply hnproj; ext u; refine ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩
    obtain ⟨⟨⟨u', v'⟩, huv⟩, hu'⟩ := htop ▸ Submodule.mem_top (R := ℂ) (x := u)
    exact ⟨(u', v'), huv, hu'⟩
  have hker_ne : LinearMap.ker pL ≠ ⊥ := by
    intro hbot; have hrn := pL.finrank_range_add_finrank_ker
    rw [hbot, finrank_bot, add_zero, hdim] at hrn; omega
  obtain ⟨⟨⟨⟨u_k, v₀⟩, hv₀_in'⟩, hv₀_ker⟩, hvk_ne⟩ :=
    Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hker_ne)
  have hu_k : u_k = 0 := LinearMap.mem_ker.mp hv₀_ker
  have hv₀_in : ((0 : ℂ × ℂ), v₀) ∈ V := hu_k ▸ hv₀_in'
  have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦ hvk_ne (Subtype.ext (Subtype.ext (Prod.ext hu_k hv0)))
  obtain ⟨δ, hδ, c₂, hc₂, hv₀_eq⟩ := real_ray_of_sesqForm2_self hv₀_ne
    (by simpa [sesqForm4, sesqForm2] using (hV ((0, v₀))).mp hv₀_in (0, v₀) hv₀_in)
  have hrange_ne : LinearMap.range pL ≠ ⊥ := by
    intro hbot
    let pR : V →ₗ[ℂ] ℂ × ℂ := (LinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)).comp V.subtype
    have hpR_inj : Function.Injective pR := by
      rw [injective_iff_map_eq_zero]; rintro ⟨⟨u', v'⟩, huv⟩ h0
      have hu0 : u' = 0 := by
        have hm : u' ∈ LinearMap.range pL := ⟨⟨(u', v'), huv⟩, rfl⟩
        rwa [hbot, Submodule.mem_bot] at hm
      exact Subtype.ext (Prod.ext hu0 h0)
    have hpR_surj : Function.Surjective pR := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hpR_inj).trans
        (hdim.trans (by rw [finrank_prod, Module.finrank_self])))
    obtain ⟨x1, hx1⟩ := hpR_surj (1, 0); obtain ⟨x2, hx2⟩ := hpR_surj (0, 1)
    have hu1 : x1.1.1 = 0 := by have hm : x1.1.1 ∈ pL.range := ⟨x1, rfl⟩; rwa [hbot] at hm
    have hu2 : x2.1.1 = 0 := by have hm : x2.1.1 ∈ pL.range := ⟨x2, rfl⟩; rwa [hbot] at hm
    have h0 := (hV x1.1).mp x1.2 x2.1 x2.2
    rw [sesqForm4, show x1.1.2 = (1, 0) from hx1, show x2.1.2 = (0, 1) from hx2, hu1, hu2] at h0
    simp [sesqForm2] at h0
  obtain ⟨⟨u₀, ⟨⟨⟨u', w₀⟩, huw_mem⟩, huw_eq⟩⟩, hu₀_ne⟩ :=
    Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hrange_ne)
  have hu₀_ne' : u₀ ≠ 0 := fun h0 ↦ hu₀_ne (Subtype.ext h0)
  have hu₀_in : (u₀, w₀) ∈ V := by rwa [show u' = u₀ from huw_eq] at huw_mem
  have hw₀_orth : (Real.cos δ : ℂ) * w₀.1 + (Real.sin δ : ℂ) * w₀.2 = 0 := by
    have h0 := (hV (u₀, w₀)).mp hu₀_in (0, v₀) hv₀_in
    dsimp only [sesqForm4, sesqForm2] at h0; rw [hv₀_eq] at h0
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      map_zero, zero_mul, sub_self, sub_zero, map_mul, map_neg, Complex.conj_ofReal] at h0
    have h1 : conj c₂ * ((-Real.sin δ : ℂ) * w₀.2 - (Real.cos δ : ℂ) * w₀.1) = 0 := by
      linear_combination h0
    have h2 := (mul_eq_zero.mp h1).resolve_left (by simp [hc₂]); linear_combination -h2
  let k : ℂ := c₂⁻¹ * ((-Real.sin δ : ℂ) * w₀.1 + (Real.cos δ : ℂ) * w₀.2)
  have hw₀_eq : w₀ = k • v₀ := by
    rw [hv₀_eq, smul_smul, show k * c₂ = (-Real.sin δ : ℂ) * w₀.1 + (Real.cos δ : ℂ) * w₀.2 by
      dsimp only [k]; field_simp]
    exact proj_unit_vec_eq hw₀_orth
  have hu₀_zero : (u₀, (0 : ℂ × ℂ)) ∈ V := by
    simpa [hw₀_eq] using V.sub_mem hu₀_in (V.smul_mem k hv₀_in)
  have hu₀_self : sesqForm2 u₀ u₀ = 0 := by
    have h0 := (hV (u₀, 0)).mp hu₀_zero (u₀, 0) hu₀_zero
    simp only [sesqForm4, sesqForm2, Prod.fst_zero, Prod.snd_zero, map_zero, zero_mul, sub_self,
      zero_sub, neg_eq_zero] at h0; exact h0
  obtain ⟨γ, hγ, c₁, hc₁, hu₀_eq⟩ := real_ray_of_sesqForm2_self hu₀_ne' hu₀_self
  let e₁ : (ℂ × ℂ) × (ℂ × ℂ) := (((-Real.sin γ : ℂ), (Real.cos γ : ℂ)), (0, 0))
  let e₂ : (ℂ × ℂ) × (ℂ × ℂ) := ((0, 0), ((-Real.sin δ : ℂ), (Real.cos δ : ℂ)))
  have he₁ : e₁ ∈ V := by
    have hsm := V.smul_mem c₁⁻¹ hu₀_zero
    rwa [Prod.smul_mk, hu₀_eq, smul_smul, inv_mul_cancel₀ hc₁, one_smul, smul_zero] at hsm
  have he₂ : e₂ ∈ V := by
    have hsm := V.smul_mem c₂⁻¹ hv₀_in
    rwa [Prod.smul_mk, hv₀_eq, smul_smul, inv_mul_cancel₀ hc₂, one_smul, smul_zero] at hsm
  refine ⟨γ, hγ, δ, hδ, fun ⟨x₁, x₂⟩ ↦ ⟨fun hx ↦ ?_, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩⟩
  · have h1 := (hV _).mp hx e₁ he₁; have h2 := (hV _).mp hx e₂ he₂
    simp only [sesqForm4, sesqForm2, e₁, e₂, map_zero, zero_mul, sub_self, map_neg,
      Complex.conj_ofReal, zero_sub, sub_zero] at h1 h2
    exact ⟨by linear_combination h1, by linear_combination -h2⟩
  · have hcomb : (x₁, x₂) = ((-Real.sin γ : ℂ) * x₁.1 + (Real.cos γ : ℂ) * x₁.2) • e₁ +
        ((-Real.sin δ : ℂ) * x₂.1 + (Real.cos δ : ℂ) * x₂.2) • e₂ := by
      have h1 := proj_unit_vec_eq hx₁; have h2 := proj_unit_vec_eq hx₂
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, e₁, e₂,
        smul_eq_mul, mul_zero, add_zero, zero_add]
      · exact congrArg Prod.fst h1
      · exact congrArg Prod.snd h1
      · exact congrArg Prod.fst h2
      · exact congrArg Prod.snd h2
    rw [hcomb]; exact V.add_mem (V.smul_mem _ he₁) (V.smul_mem _ he₂)

/-- Exhaustiveness: in the two-limit-circle case, every self-adjoint extension of `T_min` is
either a separated extension `T_{γ,δ}` or a coupled extension `T_{φ,R}`. -/
theorem eq_slSepExt_or_slCoupledExt_of_isSelfAdjoint {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂)
    {T : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r} (hmin : slMinOp h ≤ T)
    (hsa : IsSelfAdjoint T) :
    (∃ γ ∈ Set.Ico 0 Real.pi, ∃ δ ∈ Set.Ico 0 Real.pi, T = slSepExt h v₁ v₂ γ δ) ∨
      (∃ φ ∈ Set.Ico 0 Real.pi, ∃ R : SL(2, ℝ), T = slCoupledExt h v₁ v₂ φ R) := by
  have hmax := le_slMaxOp_of_slMinOp_le_of_isSelfAdjoint hmin hsa
  have hV := (isSelfAdjoint_iff_lagrangian4 hv hmin hmax).mp hsa
  let Φ := bcMap4 h v₁ v₂
  let V := (T.domain.comap (slMaxOp h).domain.subtype).map Φ
  have hdim := finrank_eq_two_of_lagrangian4 hV
  have hkT : LinearMap.ker Φ ≤ T.domain.comap (slMaxOp h).domain.subtype :=
    fun g hg ↦ hmin.1 ((ker_bcMap4_eq_min hv).le hg)
  by_cases hproj : V.map (LinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)) = ⊤
  · obtain ⟨φ, hφ, R, hVR⟩ := lagrangian4_coupled_of_full_proj hV hdim hproj
    refine Or.inr ⟨φ, hφ, R, ?_⟩
    rw [restrict_eq_iff_map_eq Φ hmax (slCoupledExt_le_slMaxOp h v₁ v₂ φ R) hkT
      (fun g hg ↦ (slMinOp_le_slCoupledExt hv φ R).1 ((ker_bcMap4_eq_min hv).le hg))]
    ext x; exact (hVR x).trans (map_bcMap4_slCoupledExt hv φ R x).symm
  · obtain ⟨γ, hγ, δ, hδ, hVS⟩ := lagrangian4_sep_of_not_full_proj hV hdim hproj
    refine Or.inl ⟨γ, hγ, δ, hδ, ?_⟩
    rw [restrict_eq_iff_map_eq Φ hmax (slSepExt_le_slMaxOp h v₁ v₂ γ δ) hkT
      (fun g hg ↦ (slMinOp_le_slSepExt hv γ δ).1 ((ker_bcMap4_eq_min hv).le hg))]
    ext x; exact (hVS x).trans (map_bcMap4_slSepExt hv γ δ x).symm

/-- Mutual exclusivity of separated and coupled self-adjoint extensions. -/
theorem slSepExt_ne_slCoupledExt {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) (γ δ φ : ℝ) (R : SL(2, ℝ)) :
    slSepExt h v₁ v₂ γ δ ≠ slCoupledExt h v₁ v₂ φ R := by
  intro heq
  obtain ⟨g, h1, h2, h3, h4⟩ := surjective_bcVal_four hv 0 0 (-Real.sin δ) (Real.cos δ)
  have hg_sep : (g : SLHilbert a b r) ∈ (slSepExt h v₁ v₂ γ δ).domain :=
    (mem_slSepExt_domain_of_mem h v₁ v₂ γ δ g).mpr
      ⟨by rw [h1, h2]; ring, by rw [h3, h4]; ring⟩
  obtain ⟨hc1, hc2⟩ := (mem_slCoupledExt_domain_of_mem h v₁ v₂ φ R g).mp (heq ▸ hg_sep)
  simp only [h1, h2, h3, h4, mul_zero, add_zero] at hc1 hc2
  have h1r := congrArg Complex.re hc1; have h2r := congrArg Complex.re hc2
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at h1r h2r
  nlinarith [Real.sin_sq_add_cos_sq δ]

private lemma eq_of_sin_sub_eq_zero {α β : ℝ} (hα : α ∈ Set.Ico 0 Real.pi)
    (hβ : β ∈ Set.Ico 0 Real.pi) (hsin : Real.sin (β - α) = 0) : α = β := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hlt1 : -Real.pi < β - α := by linarith [hα.2, hβ.1]
  have hlt2 : β - α < Real.pi := by linarith [hα.1, hβ.2]
  have hk0 : k = 0 := by
    have hk1 : -1 < k := by exact_mod_cast (by nlinarith [Real.pi_pos, hk] : (-1 : ℝ) < k)
    have hk2 : k < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos, hk] : (k : ℝ) < 1)
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk; linarith

private lemma eq_of_trig_vanish {α β : ℝ} (hα : α ∈ Set.Ico 0 Real.pi)
    (hβ : β ∈ Set.Ico 0 Real.pi)
    (hc : (Real.cos β : ℂ) * -(Real.sin α : ℂ) + (Real.sin β : ℂ) * (Real.cos α : ℂ) = 0) :
    α = β := by
  have hre := congrArg Complex.re hc
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
  exact eq_of_sin_sub_eq_zero hα hβ (by rw [Real.sin_sub]; linarith)

/-- Uniqueness of separated parameters `(γ, δ) ∈ [0, π)²`. -/
theorem eq_of_slSepExt_eq {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂)
    {γ₁ γ₂ δ₁ δ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Ico 0 Real.pi) (hγ₂ : γ₂ ∈ Set.Ico 0 Real.pi)
    (hδ₁ : δ₁ ∈ Set.Ico 0 Real.pi) (hδ₂ : δ₂ ∈ Set.Ico 0 Real.pi)
    (heq : slSepExt h v₁ v₂ γ₁ δ₁ = slSepExt h v₁ v₂ γ₂ δ₂) : γ₁ = γ₂ ∧ δ₁ = δ₂ := by
  obtain ⟨g, h1, h2, h3, h4⟩ :=
    surjective_bcVal_four hv (-Real.sin γ₁) (Real.cos γ₁) (-Real.sin δ₁) (Real.cos δ₁)
  have hg1 : (g : SLHilbert a b r) ∈ (slSepExt h v₁ v₂ γ₁ δ₁).domain :=
    (mem_slSepExt_domain_of_mem h v₁ v₂ γ₁ δ₁ g).mpr
      ⟨by rw [h1, h2]; ring, by rw [h3, h4]; ring⟩
  obtain ⟨hcL, hcR⟩ := (mem_slSepExt_domain_of_mem h v₁ v₂ γ₂ δ₂ g).mp (heq ▸ hg1)
  simp only [h1, h2] at hcL; simp only [h3, h4] at hcR
  exact ⟨eq_of_trig_vanish hγ₁ hγ₂ hcL, eq_of_trig_vanish hδ₁ hδ₂ hcR⟩

/-- Uniqueness of coupled parameters `(φ, R) ∈ [0, π) × SL(2, ℝ)`. -/
theorem eq_of_slCoupledExt_eq {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂)
    {φ₁ φ₂ : ℝ} (hφ₁ : φ₁ ∈ Set.Ico 0 Real.pi) (hφ₂ : φ₂ ∈ Set.Ico 0 Real.pi)
    {R₁ R₂ : SL(2, ℝ)}
    (heq : slCoupledExt h v₁ v₂ φ₁ R₁ = slCoupledExt h v₁ v₂ φ₂ R₂) : φ₁ = φ₂ ∧ R₁ = R₂ := by
  obtain ⟨g₁, h11, h12, h13, h14⟩ := surjective_bcVal_four hv 1 0
    (Complex.exp (I * φ₁) * (R₁ 0 0 : ℂ)) (Complex.exp (I * φ₁) * (R₁ 1 0 : ℂ))
  obtain ⟨g₂, h21, h22, h23, h24⟩ := surjective_bcVal_four hv 0 1
    (Complex.exp (I * φ₁) * (R₁ 0 1 : ℂ)) (Complex.exp (I * φ₁) * (R₁ 1 1 : ℂ))
  have hg₁_mem : (g₁ : SLHilbert a b r) ∈ (slCoupledExt h v₁ v₂ φ₁ R₁).domain :=
    (mem_slCoupledExt_domain_of_mem h v₁ v₂ φ₁ R₁ g₁).mpr
      ⟨by rw [h11, h12, h13]; ring, by rw [h11, h12, h14]; ring⟩
  have hg₂_mem : (g₂ : SLHilbert a b r) ∈ (slCoupledExt h v₁ v₂ φ₁ R₁).domain :=
    (mem_slCoupledExt_domain_of_mem h v₁ v₂ φ₁ R₁ g₂).mpr
      ⟨by rw [h21, h22, h23]; ring, by rw [h21, h22, h24]; ring⟩
  obtain ⟨e00, e10⟩ := (mem_slCoupledExt_domain_of_mem h v₁ v₂ φ₂ R₂ g₁).mp (heq ▸ hg₁_mem)
  obtain ⟨e01, e11⟩ := (mem_slCoupledExt_domain_of_mem h v₁ v₂ φ₂ R₂ g₂).mp (heq ▸ hg₂_mem)
  simp only [h11, h12, h13, h14, mul_one, mul_zero, add_zero] at e00 e10
  simp only [h21, h22, h23, h24, mul_one, mul_zero, zero_add] at e01 e11
  have hmul_exp (x y : ℝ)
      (hxy : Complex.exp (I * φ₁) * (x : ℂ) = Complex.exp (I * φ₂) * (y : ℂ)) :
      Complex.exp (I * (φ₁ - φ₂ : ℝ)) * (x : ℂ) = (y : ℂ) := by
    have := congrArg (Complex.exp (-I * φ₂) * ·) hxy
    rwa [show Complex.exp (-I * φ₂) * (Complex.exp (I * φ₁) * (x : ℂ)) =
        Complex.exp (I * (φ₁ - φ₂ : ℝ)) * (x : ℂ) by
          rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring,
      show Complex.exp (-I * φ₂) * (Complex.exp (I * φ₂) * (y : ℂ)) = (y : ℂ) by
        rw [← mul_assoc, ← Complex.exp_add]; simp] at this
  have f00 := hmul_exp (R₁ 0 0) (R₂ 0 0) e00; have f01 := hmul_exp (R₁ 0 1) (R₂ 0 1) e01
  have f10 := hmul_exp (R₁ 1 0) (R₂ 1 0) e10; have f11 := hmul_exp (R₁ 1 1) (R₂ 1 1) e11
  have him_eq (x y : ℝ) (h : Complex.exp (I * (φ₁ - φ₂ : ℝ)) * (x : ℂ) = (y : ℂ)) :
      Real.sin (φ₁ - φ₂) * x = 0 := by
    have him := congrArg Complex.im h
    rw [show I * ((φ₁ - φ₂ : ℝ) : ℂ) = ((φ₁ - φ₂ : ℝ) : ℂ) * I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, zero_add] at him; exact him
  have hsin : Real.sin (φ₁ - φ₂) = 0 := by
    by_contra hne
    have ha0 : R₁ 0 0 = 0 := (mul_eq_zero.mp (him_eq _ _ f00)).resolve_left hne
    have hb0 : R₁ 0 1 = 0 := (mul_eq_zero.mp (him_eq _ _ f01)).resolve_left hne
    have hd := R₁.det_coe; rw [Matrix.det_fin_two, ha0, hb0] at hd; norm_num at hd
  have hφ : φ₁ = φ₂ := (eq_of_sin_sub_eq_zero hφ₂ hφ₁ hsin).symm
  refine ⟨hφ, ?_⟩; subst hφ
  simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    Complex.ofReal_inj] at f00 f01 f10 f11
  ext i j; fin_cases i <;> fin_cases j <;> assumption

end TwoLimitCircleExtensions

/-! ### 3. Self-Adjoint Extensions in the One-LC / One-LP Case -/

section OneLimitCircleExtensions

variable {a b : EReal} {p q r : ℝ → ℝ}

private def slOneLCCond_linear (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (γ : ℝ) : (slMaxOp h).domain →ₗ[ℂ] ℂ where
  toFun g := (Real.cos γ : ℂ) * bcVal1Left h v₂ g + (Real.sin γ : ℂ) * bcVal2Left h v₁ g
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

/-- Self-adjoint extension `T_γ` of `T_min` in the left-LC / right-LP case with boundary
condition `cos(γ) g̃(a) + sin(γ) g̃'(a) = 0`. -/
def slOneLCExt (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (γ : ℝ) :
    SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r :=
  slRestrictDom h (LinearMap.ker (slOneLCCond_linear h v₁ v₂ γ))

/-- Domain inclusion `(slOneLCExt h v₁ v₂ γ).domain ≤ (slMaxOp h).domain`. -/
theorem slOneLCExt_domain_le (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (γ : ℝ) : (slOneLCExt h v₁ v₂ γ).domain ≤ (slMaxOp h).domain :=
  (slRestrictDom_le_slMaxOp h _).1

/-- Operator inclusion `T_γ ≤ T_max`. -/
theorem slOneLCExt_le_slMaxOp (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (γ : ℝ) : slOneLCExt h v₁ v₂ γ ≤ slMaxOp h := slRestrictDom_le_slMaxOp h _

/-- Action `T_γ g = T_max g` for `g ∈ dom(T_γ)`. -/
theorem slOneLCExt_apply_eq (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (γ : ℝ) (g : (slOneLCExt h v₁ v₂ γ).domain) :
    slOneLCExt h v₁ v₂ γ g =
      slMaxOp h ⟨(g : SLHilbert a b r), slOneLCExt_domain_le h v₁ v₂ γ g.2⟩ :=
  (slOneLCExt_le_slMaxOp h v₁ v₂ γ).2 (x := g)
    (y := ⟨g.1, slOneLCExt_domain_le h v₁ v₂ γ g.2⟩) rfl

/-- Domain membership characterization for `T_γ` on `dom(T_max)`. -/
@[simp, grind =] theorem mem_slOneLCExt_domain_of_mem (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) (γ : ℝ) (g : (slMaxOp h).domain) :
    (g : SLHilbert a b r) ∈ (slOneLCExt h v₁ v₂ γ).domain ↔
      (Real.cos γ : ℂ) * bcVal1Left h v₂ g + (Real.sin γ : ℂ) * bcVal2Left h v₁ g = 0 := by
  change (g : SLHilbert a b r) ∈ (slRestrictDom h _).domain ↔ _
  rw [mem_slRestrictDom_iff]
  simp only [LinearMap.mem_ker, slOneLCCond_linear, LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun ⟨_, hbc⟩ ↦ hbc, fun hbc ↦ ⟨g.2, hbc⟩⟩

/-- Domain membership characterization for `T_γ`. -/
theorem mem_slOneLCExt_domain_iff (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    (γ : ℝ) (g : SLHilbert a b r) :
    g ∈ (slOneLCExt h v₁ v₂ γ).domain ↔ ∃ hg : g ∈ (slMaxOp h).domain,
      (Real.cos γ : ℂ) * bcVal1Left h v₂ ⟨g, hg⟩ +
        (Real.sin γ : ℂ) * bcVal2Left h v₁ ⟨g, hg⟩ = 0 := by
  change g ∈ (slRestrictDom h _).domain ↔ _; rw [mem_slRestrictDom_iff]
  simp only [LinearMap.mem_ker, slOneLCCond_linear, LinearMap.coe_mk, AddHom.coe_mk]

/-- Dirichlet case `γ = 0` in the left-LC / right-LP regime: `g ∈ dom(T_0)` iff `g̃(a) = 0`. -/
theorem mem_slOneLCExt_zero_domain_of_mem (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) (g : (slMaxOp h).domain) :
    (g : SLHilbert a b r) ∈ (slOneLCExt h v₁ v₂ 0).domain ↔ bcVal1Left h v₂ g = 0 := by
  simp [mem_slOneLCExt_domain_of_mem]

/-- Full-Hilbert domain characterization for `T_0` in the left-LC / right-LP regime. -/
theorem mem_slOneLCExt_zero_domain_iff (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) (g : SLHilbert a b r) :
    g ∈ (slOneLCExt h v₁ v₂ 0).domain ↔
      ∃ hg : g ∈ (slMaxOp h).domain, bcVal1Left h v₂ ⟨g, hg⟩ = 0 := by
  simp [mem_slOneLCExt_domain_iff]

/-- Operator inclusion `T_min ≤ T_γ` in the left-LC / right-LP case. -/
theorem slMinOp_le_slOneLCExt {h : Hypothesis2_1 a b p q r} (hLP : IsLimitPointAtRight a b p q r)
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLLeftBoundaryFrame h v₁ v₂) (γ : ℝ) :
    slMinOp h ≤ slOneLCExt h v₁ v₂ γ :=
  slMinOp_le_slRestrictDom fun g hg_min ↦ by
    obtain ⟨hg, h1, h2⟩ := (mem_slMinOp_domain_iff_oneLC_bcVal_eq_zero hLP hv g).mp hg_min
    exact ⟨hg, by simp [slOneLCCond_linear, h1, h2]⟩

private def bcMap2 (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) :
    (slMaxOp h).domain →ₗ[ℂ] ℂ × ℂ where
  toFun g := (bcVal1Left h v₂ g, bcVal2Left h v₁ g)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private lemma isSelfAdjoint_iff_lagrangian2 {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLLeftBoundaryFrame h v₁ v₂) {T : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r}
    (hmin : slMinOp h ≤ T) (hmax : T ≤ slMaxOp h) :
    IsSelfAdjoint T ↔
      ∀ z : ℂ × ℂ, z ∈ (T.domain.comap (slMaxOp h).domain.subtype).map (bcMap2 h v₁ v₂) ↔
        ∀ w ∈ (T.domain.comap (slMaxOp h).domain.subtype).map (bcMap2 h v₁ v₂),
          sesqForm2 w z = 0 := by
  have heq := isSelfAdjoint_iff_lagrangian_of (bcMap2 h v₁ v₂) (fun x y ↦ -sesqForm2 x y)
    (fun ⟨α₁, α₂⟩ ↦ by
      obtain ⟨g, h1, h2⟩ := surjective_bcVal_two_left hv α₁ α₂; exact ⟨g, Prod.ext h1 h2⟩)
    (fun g hg ↦ by
      change (g : SLHilbert a b r) ∈ (slMinOp h).domain
      rw [mem_slMinOp_domain_iff_oneLC_bcVal_eq_zero_of_mem hLP hv]
      exact Prod.ext_iff.mp (LinearMap.mem_ker.mp hg))
    (fun f g ↦ by
      rw [wronskianConjRight_eq_zero_of_isLimitPointAtRight h hLP f g, zero_sub,
        wronskianConjLeft_eq_bcVal_of_leftFrame hv f g]; rfl) hmin hmax
  simpa only [neg_eq_zero] using heq

private lemma map_bcMap2_slOneLCExt {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLLeftBoundaryFrame h v₁ v₂) (γ : ℝ) (x : ℂ × ℂ) :
    x ∈ ((slOneLCExt h v₁ v₂ γ).domain.comap (slMaxOp h).domain.subtype).map (bcMap2 h v₁ v₂) ↔
      (Real.cos γ : ℂ) * x.1 + (Real.sin γ : ℂ) * x.2 = 0 := by
  constructor
  · rintro ⟨g, hg, rfl⟩; exact (mem_slOneLCExt_domain_of_mem h v₁ v₂ γ g).mp hg
  · intro hx; obtain ⟨g, h1, h2⟩ := surjective_bcVal_two_left hv x.1 x.2
    exact ⟨g, (mem_slOneLCExt_domain_of_mem h v₁ v₂ γ g).mpr (by rwa [h1, h2]), Prod.ext h1 h2⟩

/-- Self-adjointness of `T_γ` for all `γ : ℝ` in the left-LC / right-LP case. -/
theorem isSelfAdjoint_slOneLCExt {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLLeftBoundaryFrame h v₁ v₂) (γ : ℝ) : IsSelfAdjoint (slOneLCExt h v₁ v₂ γ) := by
  rw [isSelfAdjoint_iff_lagrangian2 hLP hv (slMinOp_le_slOneLCExt hLP hv γ)
    (slOneLCExt_le_slMaxOp h v₁ v₂ γ)]
  intro z; simp only [map_bcMap2_slOneLCExt hv γ z]
  constructor
  · intro hz w hw; exact sesqForm2_line_eq_zero ((map_bcMap2_slOneLCExt hv γ w).mp hw) hz
  · intro horth
    have h1 := horth (-Real.sin γ, Real.cos γ) ((map_bcMap2_slOneLCExt hv γ _).mpr (by ring))
    simp only [sesqForm2, map_neg, Complex.conj_ofReal] at h1; linear_combination -h1

/-- Exhaustiveness: in the left-LC / right-LP case, every self-adjoint extension of `T_min`
equals `T_γ` for some `γ ∈ [0, π)`. -/
theorem eq_slOneLCExt_of_isSelfAdjoint {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLLeftBoundaryFrame h v₁ v₂) {T : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r}
    (hmin : slMinOp h ≤ T) (hsa : IsSelfAdjoint T) :
    ∃ γ ∈ Set.Ico 0 Real.pi, T = slOneLCExt h v₁ v₂ γ := by
  have hmax := le_slMaxOp_of_slMinOp_le_of_isSelfAdjoint hmin hsa
  have hV := (isSelfAdjoint_iff_lagrangian2 hLP hv hmin hmax).mp hsa
  let Φ := bcMap2 h v₁ v₂
  let V := (T.domain.comap (slMaxOp h).domain.subtype).map Φ
  have hV_ne : V ≠ ⊥ := by
    intro hbot
    have h10 : ((1 : ℂ), (0 : ℂ)) ∈ V := (hV (1, 0)).mpr fun w hw ↦ by
      change w ∈ V at hw; rw [hbot, Submodule.mem_bot] at hw; subst hw; simp [sesqForm2]
    rw [hbot, Submodule.mem_bot] at h10; simp at h10
  obtain ⟨⟨z, hz_mem⟩, hz_ne⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hV_ne)
  obtain ⟨γ, hγ, c, hc, hz_eq⟩ := real_ray_of_sesqForm2_self
    (z := z) (fun h0 ↦ hz_ne (Subtype.ext h0)) ((hV z).mp hz_mem z hz_mem)
  let e : ℂ × ℂ := ((-Real.sin γ : ℂ), (Real.cos γ : ℂ))
  have he_mem : e ∈ V := by
    have hsm := V.smul_mem c⁻¹ hz_mem; rwa [hz_eq, smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
  refine ⟨γ, hγ, ?_⟩
  have hk_min : LinearMap.ker Φ ≤ (slMinOp h).domain.comap (slMaxOp h).domain.subtype :=
    fun g hg ↦ by
      change (g : SLHilbert a b r) ∈ (slMinOp h).domain
      rw [mem_slMinOp_domain_iff_oneLC_bcVal_eq_zero_of_mem hLP hv]
      exact Prod.ext_iff.mp (LinearMap.mem_ker.mp hg)
  rw [restrict_eq_iff_map_eq Φ hmax (slOneLCExt_le_slMaxOp h v₁ v₂ γ)
    (fun _ hg ↦ hmin.1 (hk_min hg)) (fun _ hg ↦ (slMinOp_le_slOneLCExt hLP hv γ).1 (hk_min hg))]
  ext x; rw [map_bcMap2_slOneLCExt hv γ x]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h0 := (hV x).mp hx e he_mem
    simp only [sesqForm2, e, map_neg, Complex.conj_ofReal] at h0; linear_combination -h0
  · rw [proj_unit_vec_eq hx]; exact V.smul_mem _ he_mem

/-- Uniqueness of the boundary-condition parameter `γ ∈ [0, π)` in the left-LC / right-LP
case. -/
theorem eq_of_slOneLCExt_eq {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLLeftBoundaryFrame h v₁ v₂)
    {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Ico 0 Real.pi) (hγ₂ : γ₂ ∈ Set.Ico 0 Real.pi)
    (heq : slOneLCExt h v₁ v₂ γ₁ = slOneLCExt h v₁ v₂ γ₂) : γ₁ = γ₂ := by
  obtain ⟨g, h1, h2⟩ := surjective_bcVal_two_left hv (-Real.sin γ₁) (Real.cos γ₁)
  have hg1 : (g : SLHilbert a b r) ∈ (slOneLCExt h v₁ v₂ γ₁).domain :=
    (mem_slOneLCExt_domain_of_mem h v₁ v₂ γ₁ g).mpr (by rw [h1, h2]; ring)
  have hc := (mem_slOneLCExt_domain_of_mem h v₁ v₂ γ₂ g).mp (heq ▸ hg1)
  simp only [h1, h2] at hc; exact eq_of_trig_vanish hγ₁ hγ₂ hc

/-- Existence and uniqueness of the boundary-condition parameter `γ ∈ [0, π)` for any
self-adjoint extension of `T_min` in the left-LC / right-LP case. -/
theorem existsUnique_slOneLCExt_of_isSelfAdjoint {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLLeftBoundaryFrame h v₁ v₂) {T : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r}
    (hmin : slMinOp h ≤ T) (hsa : IsSelfAdjoint T) :
    ∃! γ : ℝ, γ ∈ Set.Ico 0 Real.pi ∧ T = slOneLCExt h v₁ v₂ γ := by
  obtain ⟨γ, hγ, rfl⟩ := eq_slOneLCExt_of_isSelfAdjoint hLP hv hmin hsa
  exact ⟨γ, ⟨hγ, rfl⟩, fun γ' ⟨hγ', heq⟩ ↦ (eq_of_slOneLCExt_eq hv hγ hγ' heq).symm⟩

end OneLimitCircleExtensions

end Papers.arxiv_2110_15913

end
