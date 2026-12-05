/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Ghaani Farashahi, "Banach Convolution
   Modules of Group Algebras on Covariant Functions of Characters of Normal Subgroups",
   arXiv:2103.04929, https://arxiv.org/abs/2103.04929. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.NormalQuotientL1
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.MeasureTheory.Measure.Count.Topology

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma

/-!
# Covariant Functions of Characters of Closed Subgroups (`arXiv:2103.04929`, Section 3)

This module formalizes Section 3 of Arash Ghaani Farashahi, *"Banach Convolution Modules of Group
Algebras on Covariant Functions of Characters of Normal Subgroups"* (`arXiv:2103.04929v1`).

## Main declarations

- `Papers.arxiv_2103_04929.IsCovariant`: the right covariance condition `ψ (x * s) = ξ s * ψ x`
  for a character `ξ : PontryaginDual N` (`eq. (3.1)` / ``).
- `Papers.arxiv_2103_04929.CovariantCc`: the space `𝒞_c(G | N)` of continuous complex-valued
  functions on `G` with compact support modulo `N`.
- `Papers.arxiv_2103_04929.CovariantSpace`: the space `𝒞_ξ(G, N)` of `ξ`-covariant functions in
  `𝒞_c(G | N)`.
- `Papers.arxiv_2103_04929.twistFun`, `Papers.arxiv_2103_04929.twistOperator`,
  `Papers.arxiv_2103_04929.twistOperator_surjective`: the character-twisted Weil projection
  `T_ξ : C_c(G, ℂ) →ₗ[ℂ] 𝒞_ξ(G, N)` and its surjectivity onto `𝒞_ξ(G, N)`.
- `Papers.arxiv_2103_04929.remark_J1_twistOperator_one`,
  `Papers.arxiv_2103_04929.trivialCharEquivCc`: Remark `` identifying `T_1 = T_N`
  and `𝒞_1(G, N) ≃ₗ[ℂ] C_c(G ⧸ N, ℂ)`.
- `Papers.arxiv_2103_04929.covariantLpNorm`, `Papers.arxiv_2103_04929.CovariantPreLp`: the
  quotient `L^p` norm `‖ψ‖_{(p)}` (`eq. (3.2)` / ``) and the normed linear space
  `(𝒞_ξ(G, N), ‖·‖_{(p)})`.
- `Papers.arxiv_2103_04929.remark_J1_p_norm_eq`: Remark `` identifying `‖ψ‖_{(p)}`
  with `‖ψ̃‖_{L^p(G/N)}` when `ξ = 1`.
- `Papers.arxiv_2103_04929.prop_NC_norm_p`, `Papers.arxiv_2103_04929.remark_NC_norm_p_prob`,
  `Papers.arxiv_2103_04929.counterexample_NC_norm_p`: repaired Proposition ``
  (`‖ψ‖_{(p)} = λ_N(N)^{-1/p} ‖ψ‖_{L^p(G)}`), probability-measure specialization, and compiling
  non-abelian counterexample to the printed `+1/p` exponent in `eq. `.
-/

open Set Filter Function TopologicalSpace MeasureTheory CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace Papers.arxiv_2103_04929

public section

/-! ### Auxiliary topological lemmas for closed subgroups -/

section Helpers

private lemma t2Space_quotient_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} (hN : IsClosed (N : Set G)) : T2Space (G ⧸ N) := by
  rw [t2_iff_isClosed_diagonal, ← ((QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
    (QuotientGroup.isOpenQuotientMap_mk (N := N))).isQuotientMap.isClosed_preimage]
  have hpre : (Prod.map (QuotientGroup.mk : G → G ⧸ N) QuotientGroup.mk) ⁻¹'
      Set.diagonal (G ⧸ N) = (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (N : Set G) := by
    ext ⟨a, b⟩; simp [Set.mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]; exact hN.preimage (continuous_fst.inv.mul continuous_snd)

private lemma circle_mul_conj (z : Circle) : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by
  rw [RCLike.mul_conj, Circle.norm_coe]
  norm_num

end Helpers

/-! ### Covariant functions and spaces `𝒞_c(G | N)`, `𝒞_ξ(G, N)` -/

section Definitions

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A function `ψ : G → ℂ` is `ξ`-covariant for a continuous character `ξ : PontryaginDual N`
if `ψ (x * s) = ξ s * ψ x` for all `x ∈ G` and `s ∈ N` (`eq. `). -/
@[expose] def IsCovariant {N : Subgroup G} (ξ : PontryaginDual N) (ψ : G → ℂ) : Prop :=
  ∀ (x : G) (s : N), ψ (x * (s : G)) = (ξ s : ℂ) * ψ x

theorem isCovariant_def {N : Subgroup G} (ξ : PontryaginDual N) (ψ : G → ℂ) :
    IsCovariant ξ ψ ↔ ∀ (x : G) (s : N), ψ (x * (s : G)) = (ξ s : ℂ) * ψ x := Iff.rfl

/-- A function `ψ : G → ℂ` has compact support modulo `N` if it vanishes outside the preimage of
some compact subset of `G ⧸ N` (implied by compactness of `q '' tsupport ψ`, and equivalent to it
when `N` is closed and `‖ψ‖` is right `N`-invariant;
see `isCompact_image_tsupport_of_rightInvariant`).
-/
@[expose] def HasCompactQuotientSupport (N : Subgroup G) (ψ : G → ℂ) : Prop :=
  ∃ K : Set (G ⧸ N), IsCompact K ∧ ∀ x : G, (x : G ⧸ N) ∉ K → ψ x = 0

theorem hasCompactQuotientSupport_of_isCompact_image {N : Subgroup G} {ψ : G → ℂ}
    (hK : IsCompact ((QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ)) :
    HasCompactQuotientSupport N ψ :=
  ⟨(QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ, hK, fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ⟨x, hmem, rfl⟩⟩

theorem isCompact_image_tsupport_of_rightInvariant [IsTopologicalGroup G] {N : Subgroup G}
    (hN : IsClosed (N : Set G)) {ψ : G → ℂ} (hsupp : HasCompactQuotientSupport N ψ)
    (hnorm : ∀ (x : G) (s : N), ‖ψ (x * (s : G))‖ = ‖ψ x‖) :
    IsCompact ((QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ) := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed hN
  obtain ⟨K, hKc, hK0⟩ := hsupp
  have htsupp_sub : tsupport ψ ⊆ (QuotientGroup.mk : G → G ⧸ N) ⁻¹' K :=
    closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx (hK0 x hxK))
      (hKc.isClosed.preimage QuotientGroup.continuous_mk)
  have hsat : (QuotientGroup.mk : G → G ⧸ N) ⁻¹'
      ((QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ) = tsupport ψ := by
    refine subset_antisymm (fun x ⟨y, hy, hyx⟩ ↦ ?_) (Set.subset_preimage_image _ _)
    rw [QuotientGroup.eq] at hyx
    let s : N := ⟨y⁻¹ * x, hyx⟩
    have hmul : y * (s : G) = x := mul_inv_cancel_left y x
    have hpre_supp : (Homeomorph.mulRight (s : G)) ⁻¹' Function.support ψ =
        Function.support ψ := by
      ext z
      change z * (s : G) ∈ Function.support ψ ↔ z ∈ Function.support ψ
      simp only [Function.mem_support, ne_eq]
      constructor <;> intro h h0 <;> apply h
      · rw [← norm_eq_zero, hnorm z s, norm_eq_zero]; exact h0
      · rw [← norm_eq_zero, ← hnorm z s, norm_eq_zero]; exact h0
    have hmem : y * (s : G) ∈ tsupport ψ := by
      change (Homeomorph.mulRight (s : G)) y ∈ closure (Function.support ψ)
      rw [← Set.mem_preimage, (Homeomorph.mulRight (s : G)).preimage_closure, hpre_supp]
      exact hy
    rwa [hmul] at hmem
  have hclosed_im : IsClosed ((QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ) := by
    rw [← QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isClosed_preimage, hsat]
    exact isClosed_tsupport ψ
  exact hKc.of_isClosed_subset hclosed_im (Set.image_subset_iff.mpr htsupp_sub)

end Definitions

/-- The space `𝒞_c(G | N)` of continuous complex-valued functions on `G` with compact support
modulo `N`. -/
@[ext]
structure CovariantCc (G : Type*) [Group G] [TopologicalSpace G] (N : Subgroup G) where
  /-- The underlying continuous function on `G`. -/
  toContinuousMap : C(G, ℂ)
  /-- Compactness of support modulo `N`. -/
  hasCompactQuotientSupport' : HasCompactQuotientSupport N toContinuousMap

namespace CovariantCc

variable {G : Type*} [Group G] [TopologicalSpace G]

instance {N : Subgroup G} : CoeFun (CovariantCc G N) (fun _ ↦ G → ℂ) where
  coe ψ := ψ.toContinuousMap

@[simp]
theorem coe_mk {N : Subgroup G} (f : C(G, ℂ)) (hf : HasCompactQuotientSupport N f) :
    ((⟨f, hf⟩ : CovariantCc G N) : G → ℂ) = f := rfl

@[continuity, fun_prop]
protected theorem continuous {N : Subgroup G} (ψ : CovariantCc G N) : Continuous ψ :=
  ψ.toContinuousMap.continuous

noncomputable instance {N : Subgroup G} : Zero (CovariantCc G N) where
  zero := ⟨0, ⟨∅, isCompact_empty, fun _ _ ↦ rfl⟩⟩

@[simp]
theorem coe_zero {N : Subgroup G} : ((0 : CovariantCc G N) : G → ℂ) = 0 := rfl

noncomputable instance {N : Subgroup G} : Add (CovariantCc G N) where
  add ψ₁ ψ₂ :=
    ⟨ψ₁.toContinuousMap + ψ₂.toContinuousMap, by
      obtain ⟨K₁, hK₁, h0₁⟩ := ψ₁.hasCompactQuotientSupport'
      obtain ⟨K₂, hK₂, h0₂⟩ := ψ₂.hasCompactQuotientSupport'
      refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun x hx ↦ ?_⟩
      simp only [Set.mem_union, not_or] at hx
      simp [h0₁ x hx.1, h0₂ x hx.2]⟩

@[simp]
theorem coe_add {N : Subgroup G} (ψ₁ ψ₂ : CovariantCc G N) :
    ((ψ₁ + ψ₂ : CovariantCc G N) : G → ℂ) = ψ₁ + ψ₂ := rfl

noncomputable instance {N : Subgroup G} : Neg (CovariantCc G N) where
  neg ψ :=
    ⟨-ψ.toContinuousMap, by
      obtain ⟨K, hK, h0⟩ := ψ.hasCompactQuotientSupport'
      exact ⟨K, hK, fun x hx ↦ by simp [h0 x hx]⟩⟩

@[simp]
theorem coe_neg {N : Subgroup G} (ψ : CovariantCc G N) :
    ((-ψ : CovariantCc G N) : G → ℂ) = -ψ := rfl

noncomputable instance {N : Subgroup G} : Sub (CovariantCc G N) where
  sub ψ₁ ψ₂ :=
    ⟨ψ₁.toContinuousMap - ψ₂.toContinuousMap, by
      obtain ⟨K₁, hK₁, h0₁⟩ := ψ₁.hasCompactQuotientSupport'
      obtain ⟨K₂, hK₂, h0₂⟩ := ψ₂.hasCompactQuotientSupport'
      refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun x hx ↦ ?_⟩
      simp only [Set.mem_union, not_or] at hx
      simp [h0₁ x hx.1, h0₂ x hx.2]⟩

@[simp]
theorem coe_sub {N : Subgroup G} (ψ₁ ψ₂ : CovariantCc G N) :
    ((ψ₁ - ψ₂ : CovariantCc G N) : G → ℂ) = ψ₁ - ψ₂ := rfl

noncomputable instance {N : Subgroup G} : SMul ℂ (CovariantCc G N) where
  smul c ψ :=
    ⟨c • ψ.toContinuousMap, by
      obtain ⟨K, hK, h0⟩ := ψ.hasCompactQuotientSupport'
      exact ⟨K, hK, fun x hx ↦ by simp [h0 x hx]⟩⟩

@[simp]
theorem coe_smul {N : Subgroup G} (c : ℂ) (ψ : CovariantCc G N) :
    ((c • ψ : CovariantCc G N) : G → ℂ) = c • (ψ : G → ℂ) := rfl

noncomputable instance {N : Subgroup G} : AddCommGroup (CovariantCc G N) where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  add_comm a b := by ext x; exact add_comm _ _
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg _ _

noncomputable instance {N : Subgroup G} : Module ℂ (CovariantCc G N) where
  one_smul a := by ext x; exact one_smul ℂ _
  mul_smul c₁ c₂ a := by ext x; exact mul_smul c₁ c₂ _
  smul_zero c := by ext x; exact smul_zero c
  smul_add c a b := by ext x; exact smul_add c _ _
  add_smul c₁ c₂ a := by ext x; exact add_smul c₁ c₂ _
  zero_smul a := by ext x; exact zero_smul ℂ _

end CovariantCc

/-- The space `𝒞_ξ(G, N)` of `ξ`-covariant continuous functions on `G` with compact support
modulo `N` (`Section 3`). -/
@[ext]
structure CovariantSpace (G : Type*) [Group G] [TopologicalSpace G] (N : Subgroup G)
    (ξ : PontryaginDual N) where
  /-- The underlying continuous function on `G`. -/
  toContinuousMap : C(G, ℂ)
  /-- Compactness of support modulo `N`. -/
  hasCompactQuotientSupport' : HasCompactQuotientSupport N toContinuousMap
  /-- Right `ξ`-covariance along `N`. -/
  isCovariant' : IsCovariant ξ toContinuousMap

namespace CovariantSpace

variable {G : Type*} [Group G] [TopologicalSpace G]

instance {N : Subgroup G} {ξ : PontryaginDual N} :
    CoeFun (CovariantSpace G N ξ) (fun _ ↦ G → ℂ) where
  coe ψ := ψ.toContinuousMap

@[simp]
theorem coe_mk {N : Subgroup G} {ξ : PontryaginDual N} (f : C(G, ℂ))
    (hf : HasCompactQuotientSupport N f) (hcov : IsCovariant ξ f) :
    ((⟨f, hf, hcov⟩ : CovariantSpace G N ξ) : G → ℂ) = f := rfl

@[continuity, fun_prop]
protected theorem continuous {N : Subgroup G} {ξ : PontryaginDual N} (ψ : CovariantSpace G N ξ) :
    Continuous ψ :=
  ψ.toContinuousMap.continuous

theorem isCovariant {N : Subgroup G} {ξ : PontryaginDual N} (ψ : CovariantSpace G N ξ)
    (x : G) (s : N) : ψ (x * (s : G)) = (ξ s : ℂ) * ψ x :=
  ψ.isCovariant' x s

theorem norm_mul_subgroup {N : Subgroup G} {ξ : PontryaginDual N} (ψ : CovariantSpace G N ξ)
    (x : G) (s : N) : ‖ψ (x * (s : G))‖ = ‖ψ x‖ := by
  rw [ψ.isCovariant x s, norm_mul, Circle.norm_coe, one_mul]

/-- Inclusion `𝒞_ξ(G, N) → 𝒞_c(G | N)`. -/
@[expose] def toCovariantCc {N : Subgroup G} {ξ : PontryaginDual N}
    (ψ : CovariantSpace G N ξ) : CovariantCc G N :=
  ⟨ψ.toContinuousMap, ψ.hasCompactQuotientSupport'⟩

noncomputable instance {N : Subgroup G} {ξ : PontryaginDual N} : Zero (CovariantSpace G N ξ) where
  zero := ⟨0, ⟨∅, isCompact_empty, fun _ _ ↦ rfl⟩, fun _ _ ↦ by simp⟩

@[simp]
theorem coe_zero {N : Subgroup G} {ξ : PontryaginDual N} :
    ((0 : CovariantSpace G N ξ) : G → ℂ) = 0 := rfl

noncomputable instance {N : Subgroup G} {ξ : PontryaginDual N} : Add (CovariantSpace G N ξ) where
  add ψ₁ ψ₂ :=
    ⟨ψ₁.toContinuousMap + ψ₂.toContinuousMap,
      (ψ₁.toCovariantCc + ψ₂.toCovariantCc).hasCompactQuotientSupport',
      fun x s ↦ by
        simp only [ContinuousMap.coe_add, Pi.add_apply, ψ₁.isCovariant x s, ψ₂.isCovariant x s]
        ring⟩

@[simp]
theorem coe_add {N : Subgroup G} {ξ : PontryaginDual N} (ψ₁ ψ₂ : CovariantSpace G N ξ) :
    ((ψ₁ + ψ₂ : CovariantSpace G N ξ) : G → ℂ) = ψ₁ + ψ₂ := rfl

noncomputable instance {N : Subgroup G} {ξ : PontryaginDual N} : Neg (CovariantSpace G N ξ) where
  neg ψ :=
    ⟨-ψ.toContinuousMap, (-ψ.toCovariantCc).hasCompactQuotientSupport',
      fun x s ↦ by simp [ψ.isCovariant x s]⟩

@[simp]
theorem coe_neg {N : Subgroup G} {ξ : PontryaginDual N} (ψ : CovariantSpace G N ξ) :
    ((-ψ : CovariantSpace G N ξ) : G → ℂ) = -ψ := rfl

noncomputable instance {N : Subgroup G} {ξ : PontryaginDual N} : Sub (CovariantSpace G N ξ) where
  sub ψ₁ ψ₂ :=
    ⟨ψ₁.toContinuousMap - ψ₂.toContinuousMap,
      (ψ₁.toCovariantCc - ψ₂.toCovariantCc).hasCompactQuotientSupport',
      fun x s ↦ by
        simp only [ContinuousMap.coe_sub, Pi.sub_apply, ψ₁.isCovariant x s, ψ₂.isCovariant x s]
        ring⟩

@[simp]
theorem coe_sub {N : Subgroup G} {ξ : PontryaginDual N} (ψ₁ ψ₂ : CovariantSpace G N ξ) :
    ((ψ₁ - ψ₂ : CovariantSpace G N ξ) : G → ℂ) = ψ₁ - ψ₂ := rfl

noncomputable instance {N : Subgroup G} {ξ : PontryaginDual N} : SMul ℂ (CovariantSpace G N ξ) where
  smul c ψ :=
    ⟨c • ψ.toContinuousMap, (c • ψ.toCovariantCc).hasCompactQuotientSupport',
      fun x s ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, ψ.isCovariant x s]
        ring⟩

@[simp]
theorem coe_smul {N : Subgroup G} {ξ : PontryaginDual N} (c : ℂ) (ψ : CovariantSpace G N ξ) :
    ((c • ψ : CovariantSpace G N ξ) : G → ℂ) = c • (ψ : G → ℂ) := rfl

noncomputable instance {N : Subgroup G} {ξ : PontryaginDual N} :
    AddCommGroup (CovariantSpace G N ξ) where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  add_comm a b := by ext x; exact add_comm _ _
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg _ _

noncomputable instance {N : Subgroup G} {ξ : PontryaginDual N} :
    Module ℂ (CovariantSpace G N ξ) where
  one_smul a := by ext x; exact one_smul ℂ _
  mul_smul c₁ c₂ a := by ext x; exact mul_smul c₁ c₂ _
  smul_zero c := by ext x; exact smul_zero c
  smul_add c a b := by ext x; exact smul_add c _ _
  add_smul c₁ c₂ a := by ext x; exact add_smul c₁ c₂ _
  zero_smul a := by ext x; exact zero_smul ℂ _

end CovariantSpace

/-! ### The character-twisted Weil operator `T_ξ : C_c(G, ℂ) →ₗ[ℂ] 𝒞_ξ(G, N)` -/

section TwistOperator

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {N : Subgroup G}

/-- The character-twisted Weil integral `T_ξ(f)(x) := ∫ s : N, f (x * s) * conj (ξ s) ∂μN`
(`Section 3`, `main.tex` line 225). -/
@[expose] noncomputable def twistFun (μN : Measure N) (ξ : PontryaginDual N) (f : G → ℂ) (x : G) :
    ℂ :=
  ∫ s : N, f (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ) ∂μN

omit [IsTopologicalGroup G] [BorelSpace G] in
theorem twistFun_def (μN : Measure N) (ξ : PontryaginDual N) (f : G → ℂ) (x : G) :
    twistFun μN ξ f x = ∫ s : N, f (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ) ∂μN := rfl

/-- When `ξ = 1` is the trivial character, `T_1(f)(x) = T_N(f)(xN)` (`Remark `). -/
theorem twistFun_one (μN : Measure N) [μN.IsMulLeftInvariant] (f : G → ℂ) (x : G) :
    twistFun μN 1 f x = normalQuotientIntegral μN f (x : G ⧸ N) := by
  rw [twistFun_def, normalQuotientIntegral_mk]
  simp

/-- `T_ξ(f)` satisfies the right `ξ`-covariance property for any left Haar measure `μN` on `N`. -/
theorem isCovariant_twistFun (μN : Measure N) [μN.IsMulLeftInvariant]
    (ξ : PontryaginDual N) (f : G → ℂ) : IsCovariant ξ (twistFun μN ξ f) := by
  intro x k
  rw [twistFun_def, twistFun_def]
  have h_mul : MeasurableEmbedding (fun s : N ↦ k * s) :=
    (Homeomorph.mulLeft k).toMeasurableEquiv.measurableEmbedding
  have himg := h_mul.integral_map (μ := μN)
    (fun s' : N ↦ f (x * (s' : G)) * starRingEnd ℂ (ξ s' : ℂ))
  rw [Measure.IsMulLeftInvariant.map_mul_left_eq_self k] at himg
  calc
    ∫ s : N, f ((x * (k : G)) * (s : G)) * starRingEnd ℂ (ξ s : ℂ) ∂μN
        = ∫ s : N, (ξ k : ℂ) * (f (x * ((k * s : N) : G)) *
            starRingEnd ℂ (ξ (k * s) : ℂ)) ∂μN := by
          refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
          have hchar : (ξ k : ℂ) * starRingEnd ℂ (ξ (k * s) : ℂ) = starRingEnd ℂ (ξ s : ℂ) := by
            rw [map_mul, Circle.coe_mul, map_mul, ← mul_assoc, circle_mul_conj (ξ k), one_mul]
          simp only [Subgroup.coe_mul, ← mul_assoc]
          rw [mul_comm (ξ k : ℂ), mul_assoc (f (x * (k : G) * (s : G))), hchar]
    _ = (ξ k : ℂ) * ∫ s : N, f (x * ((k * s : N) : G)) *
          starRingEnd ℂ (ξ (k * s) : ℂ) ∂μN := integral_const_mul _ _
    _ = (ξ k : ℂ) * ∫ s' : N, f (x * (s' : G)) * starRingEnd ℂ (ξ s' : ℂ) ∂μN := by
          rw [himg]

/-- For `f ∈ C_c(G, ℂ)` and closed `N ≤ G`, `T_ξ(f)` is continuous on `G`. -/
theorem continuous_twistFun [LocallyCompactSpace G] (hN : IsClosed (N : Set G))
    (μN : Measure N) [IsFiniteMeasureOnCompacts μN] (ξ : PontryaginDual N)
    {f : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Continuous (twistFun μN ξ f) := by
  rw [continuous_iff_continuousAt]; intro g₀
  obtain ⟨V, hVc, hVnhds⟩ := exists_compact_mem_nhds g₀
  let K : Set N := ((↑) : N → G) ⁻¹' (V⁻¹ * tsupport f)
  have hKc : IsCompact K := hN.isClosedEmbedding_subtypeVal.isCompact_preimage (hVc.inv.mul hfs)
  have hcontOn : ContinuousOn
      (Function.uncurry fun (g : G) (s : N) ↦ f (g * (s : G)) * starRingEnd ℂ (ξ s : ℂ))
      (V ×ˢ Set.univ) :=
    ((hfc.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))).mul
      (Complex.continuous_conj.comp
        (continuous_subtype_val.comp (ξ.continuous.comp continuous_snd)))).continuousOn
  exact (continuousOn_integral_of_compact_support hKc hcontOn fun g s hg hs ↦ by
    have h0 : f (g * (s : G)) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
      hs ⟨g⁻¹, Set.inv_mem_inv.mpr hg, g * (s : G), hmem, by simp⟩
    simp [h0]).continuousAt hVnhds

omit [IsTopologicalGroup G] [BorelSpace G] in
/-- For `f ∈ C_c(G, ℂ)` and closed `N ≤ G`, `T_ξ(f)` has compact support modulo `N`. -/
theorem hasCompactQuotientSupport_twistFun (_hN : IsClosed (N : Set G)) (μN : Measure N)
    (ξ : PontryaginDual N) {f : G → ℂ} (hfs : HasCompactSupport f) :
    HasCompactQuotientSupport N (twistFun μN ξ f) := by
  refine ⟨(QuotientGroup.mk : G → G ⧸ N) '' tsupport f,
    hfs.image QuotientGroup.continuous_mk, fun x hx ↦ ?_⟩
  rw [twistFun_def]
  have hzero : ∀ s : N, f (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ) = 0 := fun s ↦ by
    have hf0 : f (x * (s : G)) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx ⟨x * (s : G), hmem, by rw [QuotientGroup.eq]; simp⟩
    simp [hf0]
  simp [hzero]

variable [LocallyCompactSpace G]

/-- The character-twisted Weil operator `T_ξ : C_c(G, ℂ) →ₗ[ℂ] 𝒞_ξ(G, N)` (`Section 3`). -/
@[expose] noncomputable def twistOperator (hN : IsClosed (N : Set G)) (μN : Measure N)
    [μN.IsHaarMeasure] (ξ : PontryaginDual N) : C_c(G, ℂ) →ₗ[ℂ] CovariantSpace G N ξ where
  toFun f :=
    ⟨⟨twistFun μN ξ f, continuous_twistFun hN μN ξ f.continuous f.hasCompactSupport⟩,
      hasCompactQuotientSupport_twistFun hN μN ξ f.hasCompactSupport,
      isCovariant_twistFun μN ξ f⟩
  map_add' f₁ f₂ := by
    ext x
    change twistFun μN ξ (f₁ + f₂) x = twistFun μN ξ f₁ x + twistFun μN ξ f₂ x
    have hi1 : Integrable (fun s : N ↦ f₁ (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ)) μN :=
      ((f₁.continuous.comp (continuous_const.mul continuous_subtype_val)).mul
        (Complex.continuous_conj.comp
          (continuous_subtype_val.comp ξ.continuous))).integrable_of_hasCompactSupport
        ((hasCompactSupport_cosetRestrict hN f₁.hasCompactSupport x).mul_right)
    have hi2 : Integrable (fun s : N ↦ f₂ (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ)) μN :=
      ((f₂.continuous.comp (continuous_const.mul continuous_subtype_val)).mul
        (Complex.continuous_conj.comp
          (continuous_subtype_val.comp ξ.continuous))).integrable_of_hasCompactSupport
        ((hasCompactSupport_cosetRestrict hN f₂.hasCompactSupport x).mul_right)
    simp only [twistFun_def, Pi.add_apply, add_mul]
    exact integral_add hi1 hi2
  map_smul' c f := by
    ext x
    change twistFun μN ξ (c • f) x = c * twistFun μN ξ f x
    simp only [twistFun_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul c _

theorem twistOperator_apply (hN : IsClosed (N : Set G)) (μN : Measure N)
    [μN.IsHaarMeasure] (ξ : PontryaginDual N) (f : C_c(G, ℂ)) (x : G) :
    twistOperator hN μN ξ f x = ∫ s : N, f (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ) ∂μN := rfl

/-- Surjectivity of `T_ξ : C_c(G, ℂ) → 𝒞_ξ(G, N)` (`main.tex` line 236). -/
theorem twistOperator_surjective (hN : IsClosed (N : Set G)) (μN : Measure N)
    [μN.IsHaarMeasure] (ξ : PontryaginDual N) :
    Function.Surjective (twistOperator hN μN ξ) := by
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed hN
  intro ψ
  let hqK : IsCompact ((QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ) :=
    isCompact_image_tsupport_of_rightInvariant hN ψ.hasCompactQuotientSupport'
      ψ.norm_mul_subgroup
  choose sec hsec using
    (QuotientGroup.mk_surjective : Function.Surjective (QuotientGroup.mk : G → G ⧸ N))
  choose V hVc hVnhds using fun x : G ⧸ N ↦ exists_compact_mem_nhds (sec x)
  obtain ⟨t, ht⟩ := hqK.elim_finite_subcover
    (fun x ↦ (QuotientGroup.mk : G → G ⧸ N) '' interior (V x))
    (fun x ↦ QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_interior)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, sec x, mem_interior_iff_mem_nhds.mpr (hVnhds x), hsec x⟩
  let L : Set G := ⋃ x ∈ t, V x
  have hLc : IsCompact L := t.isCompact_biUnion fun x _ ↦ hVc x
  have hKL : ((QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ) ⊆
      (QuotientGroup.mk : G → G ⧸ N) '' L := fun y hy ↦ by
    obtain ⟨x, hx, g, hg, rfl⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact ⟨g, Set.mem_biUnion hx (interior_subset hg), rfl⟩
  obtain ⟨η₀, hη_one, -, hη_supp, hη_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hLc isClosed_empty (disjoint_empty L)
  let η : C_c(G, ℝ) := ⟨η₀, hη_supp⟩
  have hq_cont : Continuous (normalQuotientIntegral μN η) :=
    continuous_normalQuotientIntegral_of_hasCompactSupport hN μN η.continuous hη_supp
  have hq_pos : ∀ x ∈ (QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ,
      0 < normalQuotientIntegral μN η x := by
    intro x hx; obtain ⟨g, hgL, rfl⟩ := hKL hx; rw [normalQuotientIntegral_mk]
    have hne : η₀ (g * ((1 : N) : G)) ≠ 0 := by
      rw [OneMemClass.coe_one, mul_one, hη_one hgL]; exact one_ne_zero
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μN)
      (η₀.continuous.comp (continuous_const.mul continuous_subtype_val))
      (hasCompactSupport_cosetRestrict hN hη_supp g) (fun s ↦ (hη_Icc _).1) hne
  let liftFun : G → ℂ := fun g ↦
    ((η g / normalQuotientIntegral μN η (g : G ⧸ N) : ℝ) : ℂ) * ψ g
  have hlift_cont : Continuous liftFun := by
    let U₁ : Set G := {g | 0 < normalQuotientIntegral μN η (g : G ⧸ N)}
    let U₂ : Set G := {g | (g : G ⧸ N) ∉ (QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ}
    have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (hq_cont.comp QuotientGroup.continuous_mk)
    have hU₂ : IsOpen U₂ := hqK.isClosed.isOpen_compl.preimage QuotientGroup.continuous_mk
    rw [continuous_iff_continuousAt]; intro g
    by_cases hg : (g : G ⧸ N) ∈ (QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ
    · have hdiv_on : ContinuousOn
          (fun y : G ↦ η y / normalQuotientIntegral μN η (y : G ⧸ N)) U₁ :=
        η.continuous.continuousOn.div (hq_cont.comp QuotientGroup.continuous_mk).continuousOn
          fun y hy ↦ (show 0 < normalQuotientIntegral μN η (y : G ⧸ N) from hy).ne'
      exact ((Complex.continuous_ofReal.continuousOn.comp hdiv_on
        (Set.mapsTo_univ _ _)).mul ψ.continuous.continuousOn).continuousAt
        (hU₁.mem_nhds (hq_pos _ hg))
    · exact ((continuousOn_const (c := (0 : ℂ))).congr fun y hy ↦ by
        have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy ⟨y, hm, rfl⟩
        simp [liftFun, h0]).continuousAt (hU₂.mem_nhds hg)
  have hlift_supp : HasCompactSupport liftFun :=
    HasCompactSupport.intro' hη_supp (isClosed_tsupport η) fun g hg ↦ by
      have h0 : η g = 0 := image_eq_zero_of_notMem_tsupport hg
      simp [liftFun, h0]
  refine ⟨⟨⟨liftFun, hlift_cont⟩, hlift_supp⟩, ?_⟩
  ext x
  rw [twistOperator_apply]
  have hfactor : ∀ s : N, liftFun (x * (s : G)) * starRingEnd ℂ (ξ s : ℂ) =
      ((η (x * (s : G)) / normalQuotientIntegral μN η (x : G ⧸ N) : ℝ) : ℂ) * ψ x := fun s ↦ by
    have hmk : ((x * (s : G) : G) : G ⧸ N) = (x : G ⧸ N) := by rw [QuotientGroup.eq]; simp
    have hcov := ψ.isCovariant x s
    dsimp only [liftFun]
    rw [hmk, hcov]
    calc
      ((η (x * (s : G)) / normalQuotientIntegral μN η (x : G ⧸ N) : ℝ) : ℂ) *
          ((ξ s : ℂ) * ψ x) * starRingEnd ℂ (ξ s : ℂ)
          = ((η (x * (s : G)) / normalQuotientIntegral μN η (x : G ⧸ N) : ℝ) : ℂ) *
              ((ξ s : ℂ) * starRingEnd ℂ (ξ s : ℂ)) * ψ x := by ring
      _ = ((η (x * (s : G)) / normalQuotientIntegral μN η (x : G ⧸ N) : ℝ) : ℂ) * ψ x := by
          rw [circle_mul_conj (ξ s), mul_one]
  dsimp only [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
  rw [integral_congr_ae (ae_of_all _ hfactor), integral_mul_const]
  have hreal_int :
      ∫ s : N, ((η (x * (s : G)) / normalQuotientIntegral μN η (x : G ⧸ N) : ℝ) : ℂ) ∂μN =
        ((∫ s : N, η (x * (s : G)) / normalQuotientIntegral μN η (x : G ⧸ N) ∂μN : ℝ) : ℂ) :=
    integral_ofReal
  rw [hreal_int]
  simp_rw [div_eq_mul_inv, integral_mul_const, ← normalQuotientIntegral_mk μN (⇑η) x]
  by_cases hqx : normalQuotientIntegral μN η (x : G ⧸ N) = 0
  · have hnotmem : (x : G ⧸ N) ∉ (QuotientGroup.mk : G → G ⧸ N) '' tsupport ψ :=
      fun hm ↦ (hq_pos _ hm).ne' hqx
    have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnotmem ⟨x, hm, rfl⟩
    rw [hψ0, mul_zero]
  · rw [mul_inv_cancel₀ hqx, Complex.ofReal_one, one_mul]

/-- **Remark `` (part 1)**: for the trivial character `ξ = 1`,
`T_1(f)(x) = T_N(f)(xN)`. -/
theorem remark_J1_twistOperator_one (hN : IsClosed (N : Set G)) (μN : Measure N)
    [μN.IsHaarMeasure] (f : C_c(G, ℂ)) (x : G) :
    twistOperator hN μN 1 f x = normalQuotientIntegral μN f (x : G ⧸ N) :=
  twistFun_one μN f x

/-- **Remark `` (part 2)**: linear identification `𝒞_1(G, N) ≃ₗ[ℂ] C_c(G ⧸ N, ℂ)` via
`ψ ↦ ψ̃`, where `ψ̃(xN) = ψ(x)`. -/
@[expose] noncomputable def trivialCharEquivCc (hN : IsClosed (N : Set G)) :
    CovariantSpace G N 1 ≃ₗ[ℂ] C_c(G ⧸ N, ℂ) where
  toFun ψ :=
    descendCosetCc hN ψ.toContinuousMap
      (fun g s ↦ by simpa using ψ.isCovariant g s)
      (isCompact_image_tsupport_of_rightInvariant hN ψ.hasCompactQuotientSupport'
        ψ.norm_mul_subgroup)
  invFun Φ :=
    ⟨Φ.toContinuousMap.comp ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩,
      ⟨tsupport Φ, Φ.hasCompactSupport, fun x hx ↦ by
        have h0 : Φ (x : G ⧸ N) = 0 := image_eq_zero_of_notMem_tsupport hx
        exact h0⟩,
      fun x s ↦ by
        have hmk : ((x * (s : G) : G) : G ⧸ N) = (x : G ⧸ N) := by rw [QuotientGroup.eq]; simp
        simp [hmk]⟩
  left_inv ψ := by
    ext x
    rfl
  right_inv Φ := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H x => exact descendCosetCc_mk hN _ _ _ x
  map_add' ψ₁ ψ₂ := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H x => simp
  map_smul' c ψ := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H x => simp

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] in
@[simp]
theorem trivialCharEquivCc_apply (hN : IsClosed (N : Set G)) (ψ : CovariantSpace G N 1) (x : G) :
    trivialCharEquivCc hN ψ (x : G ⧸ N) = ψ x := rfl

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] in
@[simp]
theorem trivialCharEquivCc_symm_apply (hN : IsClosed (N : Set G)) (Φ : C_c(G ⧸ N, ℂ)) (x : G) :
    (trivialCharEquivCc hN).symm Φ x = Φ (x : G ⧸ N) := rfl

end TwistOperator

/-! ### The quotient `L^p` norm `‖·‖_{(p)}` and normed linear space `(𝒞_ξ(G, N), ‖·‖_{(p)})` -/

section LpNorm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {N : Subgroup G}

/-- Continuous map `y ↦ ‖ψ y‖ ^ p` on `G` for `ψ ∈ 𝒞_ξ(G, N)` and `0 < p`. -/
@[expose] noncomputable def covariantAbsPowMap {ξ : PontryaginDual N} (p : ℝ) (hp : 0 < p)
    (ψ : CovariantSpace G N ξ) : C(G, ℝ) where
  toFun y := ‖ψ y‖ ^ p
  continuous_toFun := Continuous.rpow_const ψ.continuous.norm fun _ ↦ Or.inr hp.le

/-- The descended function `yN ↦ ‖ψ y‖ ^ p` in `C_c(G ⧸ N, ℝ)` for `ψ ∈ 𝒞_ξ(G, N)` and `0 < p`. -/
@[expose] noncomputable def covariantAbsPow (hN : IsClosed (N : Set G)) {ξ : PontryaginDual N}
    (p : ℝ) (hp : 0 < p) (ψ : CovariantSpace G N ξ) : C_c(G ⧸ N, ℝ) :=
  descendCosetCc hN (covariantAbsPowMap p hp ψ)
    (fun y s ↦ by simp [covariantAbsPowMap, ψ.norm_mul_subgroup y s])
    (by
      have hsupp_eq : tsupport (covariantAbsPowMap p hp ψ) = tsupport ψ := by
        simp only [tsupport]
        congr 1
        ext y
        simp only [Function.mem_support, ne_eq, covariantAbsPowMap, ContinuousMap.coe_mk]
        rw [Real.rpow_eq_zero (norm_nonneg _) hp.ne', norm_eq_zero]
      rw [hsupp_eq]
      exact isCompact_image_tsupport_of_rightInvariant hN ψ.hasCompactQuotientSupport'
        ψ.norm_mul_subgroup)

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
@[simp]
theorem covariantAbsPow_mk (hN : IsClosed (N : Set G)) {ξ : PontryaginDual N}
    (p : ℝ) (hp : 0 < p) (ψ : CovariantSpace G N ξ) (y : G) :
    covariantAbsPow hN p hp ψ (y : G ⧸ N) = ‖ψ y‖ ^ p := rfl

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem covariantAbsPow_nonneg (hN : IsClosed (N : Set G)) {ξ : PontryaginDual N}
    (p : ℝ) (hp : 0 < p) (ψ : CovariantSpace G N ξ) (q : G ⧸ N) :
    0 ≤ covariantAbsPow hN p hp ψ q := by
  induction q using QuotientGroup.induction_on with
  | H y => rw [covariantAbsPow_mk]; positivity

/-- The norm `‖ψ‖_{(p)} := (∫_{G/N} |ψ(y)|^p dλ_{G/N}(yN))^{1/p}` on `𝒞_ξ(G, N)`
(`eq. `). -/
@[expose] noncomputable def covariantLpNorm (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N}
    (p : ℝ) (ψ : CovariantSpace G N ξ) : ℝ :=
  if hp : 0 < p then
    (∫ q : G ⧸ N, covariantAbsPow hN p hp ψ q ∂(normalQuotientHaar hN μG μN)) ^ (1 / p)
  else 0

theorem covariantLpNorm_of_pos (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N}
    {p : ℝ} (hp : 0 < p) (ψ : CovariantSpace G N ξ) :
    covariantLpNorm hN μG μN p ψ =
      (∫ q : G ⧸ N, covariantAbsPow hN p hp ψ q ∂(normalQuotientHaar hN μG μN)) ^ (1 / p) := by
  simp [covariantLpNorm, hp]

theorem covariantLpNorm_nonneg (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N}
    (p : ℝ) (ψ : CovariantSpace G N ξ) :
    0 ≤ covariantLpNorm hN μG μN p ψ := by
  by_cases hp : 0 < p
  · rw [covariantLpNorm_of_pos hN μG μN hp]
    exact Real.rpow_nonneg
      (integral_nonneg (covariantAbsPow_nonneg hN p hp ψ)) _
  · simp [covariantLpNorm, hp]

/-- Identity `‖ψ‖_{(p)}^p = ∫_{G/N} |ψ(y)|^p dλ_{G/N}(yN)` (`eq. `). -/
theorem covariantLpNorm_rpow_eq (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N}
    {p : ℝ} (hp : 0 < p) (ψ : CovariantSpace G N ξ) :
    (covariantLpNorm hN μG μN p ψ) ^ p =
      ∫ q : G ⧸ N, covariantAbsPow hN p hp ψ q ∂(normalQuotientHaar hN μG μN) := by
  rw [covariantLpNorm_of_pos hN μG μN hp, ← Real.rpow_mul
    (integral_nonneg (covariantAbsPow_nonneg hN p hp ψ)), one_div_mul_cancel hp.ne', Real.rpow_one]

theorem covariantLpNorm_eq_eLpNorm (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N}
    {p : ℝ} (hp : 0 < p) (ψ : CovariantSpace G N ξ) :
    covariantLpNorm hN μG μN p ψ =
      (eLpNorm (descendCoset (fun y : G ↦ ‖ψ y‖) (fun y s ↦ ψ.norm_mul_subgroup y s))
        (ENNReal.ofReal p) (normalQuotientHaar hN μG μN)).toReal := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed hN
  have : (normalQuotientHaar hN μG μN).IsHaarMeasure := normalQuotientHaar_isHaarMeasure hN μG μN
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let g := descendCoset (fun y : G ↦ ‖ψ y‖) (fun y s ↦ ψ.norm_mul_subgroup y s)
  have hg_mem : MemLp g (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) := by
    obtain ⟨K, hKc, hK0⟩ := ψ.hasCompactQuotientSupport'
    exact (continuous_descendCoset ψ.continuous.norm _).memLp_of_hasCompactSupport
      (HasCompactSupport.intro' hKc hKc.isClosed fun q hq ↦ by
        induction q using QuotientGroup.induction_on with | H y => simp [hK0 y hq])
  rw [hg_mem.eLpNorm_eq_integral_rpow_norm hp_ne hp_top, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (by positivity), covariantLpNorm_of_pos hN μG μN hp, one_div]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  induction q using QuotientGroup.induction_on with
  | H y => simp [g, covariantAbsPow_mk]

theorem covariantLpNorm_eq_zero (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N}
    {p : ℝ} (hp : 0 < p) {ψ : CovariantSpace G N ξ}
    (h0 : covariantLpNorm hN μG μN p ψ = 0) : ψ = 0 := by
  have : (normalQuotientHaar hN μG μN).IsHaarMeasure := normalQuotientHaar_isHaarMeasure hN μG μN
  have hint0 : ∫ q : G ⧸ N, covariantAbsPow hN p hp ψ q ∂(normalQuotientHaar hN μG μN) = 0 := by
    rw [← covariantLpNorm_rpow_eq hN μG μN hp ψ, h0, Real.zero_rpow hp.ne']
  have hae0 := (integral_eq_zero_iff_of_nonneg (covariantAbsPow_nonneg hN p hp ψ)
    ((covariantAbsPow hN p hp ψ).continuous.integrable_of_hasCompactSupport
      (covariantAbsPow hN p hp ψ).hasCompactSupport)).mp hint0
  have hall0 : ∀ q : G ⧸ N, covariantAbsPow hN p hp ψ q = 0 :=
    congrFun (((covariantAbsPow hN p hp ψ).continuous.ae_eq_iff_eq (normalQuotientHaar hN μG μN)
      continuous_zero).mp hae0)
  ext y
  have hy := hall0 (y : G ⧸ N)
  rw [covariantAbsPow_mk, Real.rpow_eq_zero (norm_nonneg _) hp.ne', norm_eq_zero] at hy
  exact hy

theorem covariantLpNorm_smul (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N}
    {p : ℝ} (hp : 0 < p) (c : ℂ) (ψ : CovariantSpace G N ξ) :
    covariantLpNorm hN μG μN p (c • ψ) = ‖c‖ * covariantLpNorm hN μG μN p ψ := by
  rw [covariantLpNorm_of_pos hN μG μN hp, covariantLpNorm_of_pos hN μG μN hp]
  have hpow : (covariantAbsPow hN p hp (c • ψ) : G ⧸ N → ℝ) =
      fun q ↦ (‖c‖ ^ p) * covariantAbsPow hN p hp ψ q := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H y =>
      simp [covariantAbsPow_mk, Real.mul_rpow (norm_nonneg c) (norm_nonneg (ψ y))]
  rw [hpow, integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
      (integral_nonneg (covariantAbsPow_nonneg hN p hp ψ)),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

theorem covariantLpNorm_add_le (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N}
    {p : ℝ} (hp : 1 ≤ p) (ψ₁ ψ₂ : CovariantSpace G N ξ) :
    covariantLpNorm hN μG μN p (ψ₁ + ψ₂) ≤
      covariantLpNorm hN μG μN p ψ₁ + covariantLpNorm hN μG μN p ψ₂ := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed hN
  have : (normalQuotientHaar hN μG μN).IsHaarMeasure := normalQuotientHaar_isHaarMeasure hN μG μN
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  rw [covariantLpNorm_eq_eLpNorm hN μG μN hp0, covariantLpNorm_eq_eLpNorm hN μG μN hp0,
    covariantLpNorm_eq_eLpNorm hN μG μN hp0]
  let g₁ := descendCoset (fun y : G ↦ ‖ψ₁ y‖) (fun y s ↦ ψ₁.norm_mul_subgroup y s)
  let g₂ := descendCoset (fun y : G ↦ ‖ψ₂ y‖) (fun y s ↦ ψ₂.norm_mul_subgroup y s)
  let g₁₂ := descendCoset (fun y : G ↦ ‖(ψ₁ + ψ₂) y‖)
    (fun y s ↦ (ψ₁ + ψ₂).norm_mul_subgroup y s)
  have hg₁_mem : MemLp g₁ (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) := by
    obtain ⟨K, hKc, hK0⟩ := ψ₁.hasCompactQuotientSupport'
    exact (continuous_descendCoset ψ₁.continuous.norm _).memLp_of_hasCompactSupport
      (HasCompactSupport.intro' hKc hKc.isClosed fun q hq ↦ by
        induction q using QuotientGroup.induction_on with | H y => simp [hK0 y hq])
  have hg₂_mem : MemLp g₂ (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) := by
    obtain ⟨K, hKc, hK0⟩ := ψ₂.hasCompactQuotientSupport'
    exact (continuous_descendCoset ψ₂.continuous.norm _).memLp_of_hasCompactSupport
      (HasCompactSupport.intro' hKc hKc.isClosed fun q hq ↦ by
        induction q using QuotientGroup.induction_on with | H y => simp [hK0 y hq])
  have hg₁₂_mem : MemLp g₁₂ (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) := by
    obtain ⟨K, hKc, hK0⟩ := (ψ₁ + ψ₂).hasCompactQuotientSupport'
    exact (continuous_descendCoset (ψ₁ + ψ₂).continuous.norm _).memLp_of_hasCompactSupport
      (HasCompactSupport.intro' hKc hKc.isClosed fun q hq ↦ by
        induction q using QuotientGroup.induction_on with
        | H y =>
          have h0 := hK0 y hq
          simp only [CovariantSpace.coe_add, Pi.add_apply] at h0
          simp [h0])
  have hmono : eLpNorm g₁₂ (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) ≤
      eLpNorm (g₁ + g₂) (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) := by
    refine eLpNorm_mono_ae hg₁₂_mem.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    induction q using QuotientGroup.induction_on with
    | H y =>
      simp only [g₁₂, g₁, g₂, descendCoset_mk, Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), CovariantSpace.coe_add]
      exact norm_add_le (ψ₁ y) (ψ₂ y)
  have htop_sum : eLpNorm g₁ (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) +
      eLpNorm g₂ (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hg₁_mem.eLpNorm_ne_top, hg₂_mem.eLpNorm_ne_top⟩
  calc
    (eLpNorm g₁₂ (ENNReal.ofReal p) (normalQuotientHaar hN μG μN)).toReal
        ≤ (eLpNorm (g₁ + g₂) (ENNReal.ofReal p) (normalQuotientHaar hN μG μN)).toReal :=
          ENNReal.toReal_mono (hg₁_mem.add hg₂_mem).eLpNorm_ne_top hmono
    _ ≤ (eLpNorm g₁ (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) +
          eLpNorm g₂ (ENNReal.ofReal p) (normalQuotientHaar hN μG μN)).toReal :=
          ENNReal.toReal_mono htop_sum (eLpNorm_add_le hp1)
    _ = (eLpNorm g₁ (ENNReal.ofReal p) (normalQuotientHaar hN μG μN)).toReal +
          (eLpNorm g₂ (ENNReal.ofReal p) (normalQuotientHaar hN μG μN)).toReal :=
          ENNReal.toReal_add hg₁_mem.eLpNorm_ne_top hg₂_mem.eLpNorm_ne_top

/-- The normed linear space `(𝒞_ξ(G, N), ‖·‖_{(p)})` (`Section 3`). -/
@[ext]
structure CovariantPreLp (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]
    (ξ : PontryaginDual N) (p : ℝ) where
  /-- The underlying element of `𝒞_ξ(G, N)`. -/
  toCovariantSpace : CovariantSpace G N ξ

namespace CovariantPreLp

variable {hN : IsClosed (N : Set G)} {μG : Measure G} {μN : Measure N}
  [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
  [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]
  {ξ : PontryaginDual N} {p : ℝ}

instance : CoeFun (CovariantPreLp hN μG μN ξ p) (fun _ ↦ G → ℂ) where
  coe ψ := ψ.toCovariantSpace

noncomputable instance : Zero (CovariantPreLp hN μG μN ξ p) where
  zero := ⟨0⟩

noncomputable instance : Add (CovariantPreLp hN μG μN ξ p) where
  add ψ₁ ψ₂ := ⟨ψ₁.toCovariantSpace + ψ₂.toCovariantSpace⟩

noncomputable instance : Neg (CovariantPreLp hN μG μN ξ p) where
  neg ψ := ⟨-ψ.toCovariantSpace⟩

noncomputable instance : Sub (CovariantPreLp hN μG μN ξ p) where
  sub ψ₁ ψ₂ := ⟨ψ₁.toCovariantSpace - ψ₂.toCovariantSpace⟩

noncomputable instance : SMul ℂ (CovariantPreLp hN μG μN ξ p) where
  smul c ψ := ⟨c • ψ.toCovariantSpace⟩

noncomputable instance : AddCommGroup (CovariantPreLp hN μG μN ξ p) where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  add_comm a b := by ext x; exact add_comm _ _
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg _ _

noncomputable instance : Module ℂ (CovariantPreLp hN μG μN ξ p) where
  one_smul a := by ext x; exact one_smul ℂ _
  mul_smul c₁ c₂ a := by ext x; exact mul_smul c₁ c₂ _
  smul_zero c := by ext x; exact smul_zero c
  smul_add c a b := by ext x; exact smul_add c _ _
  add_smul c₁ c₂ a := by ext x; exact add_smul c₁ c₂ _
  zero_smul a := by ext x; exact zero_smul ℂ _

noncomputable instance : Norm (CovariantPreLp hN μG μN ξ p) where
  norm ψ := covariantLpNorm hN μG μN p ψ.toCovariantSpace

theorem norm_def (ψ : CovariantPreLp hN μG μN ξ p) :
    ‖ψ‖ = covariantLpNorm hN μG μN p ψ.toCovariantSpace := rfl

/-- `NormedSpace.Core` witness for `(𝒞_ξ(G, N), ‖·‖_{(p)})`. -/
theorem normedSpaceCore (hp : 1 ≤ p) :
    NormedSpace.Core ℂ (CovariantPreLp hN μG μN ξ p) where
  norm_eq_zero_iff ψ :=
    ⟨fun h0 ↦ CovariantPreLp.ext
       (covariantLpNorm_eq_zero hN μG μN (zero_lt_one.trans_le hp) h0),
     fun h0 ↦ by
       subst h0
       rw [norm_def, covariantLpNorm_of_pos hN μG μN (zero_lt_one.trans_le hp)]
       have h0fn : (covariantAbsPow hN p (zero_lt_one.trans_le hp) (0 : CovariantSpace G N ξ) :
           G ⧸ N → ℝ) = 0 := by
         ext q
         induction q using QuotientGroup.induction_on with
         | H y => simp [covariantAbsPow_mk, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
       change (∫ q : G ⧸ N, covariantAbsPow hN p (zero_lt_one.trans_le hp)
         (0 : CovariantSpace G N ξ) q ∂(normalQuotientHaar hN μG μN)) ^ (1 / p) = 0
       simp only [h0fn, Pi.zero_apply, integral_zero, one_div]
       exact Real.zero_rpow (inv_ne_zero (zero_lt_one.trans_le hp).ne')⟩
  norm_smul c ψ :=
    covariantLpNorm_smul hN μG μN (zero_lt_one.trans_le hp) c ψ.toCovariantSpace
  norm_triangle ψ₁ ψ₂ :=
    covariantLpNorm_add_le hN μG μN hp ψ₁.toCovariantSpace ψ₂.toCovariantSpace
  norm_nonneg ψ :=
    covariantLpNorm_nonneg hN μG μN p ψ.toCovariantSpace

noncomputable instance [hp : Fact (1 ≤ p)] : NormedAddCommGroup (CovariantPreLp hN μG μN ξ p) :=
  NormedAddCommGroup.ofCore (normedSpaceCore hp.out)

noncomputable instance [hp : Fact (1 ≤ p)] : NormedSpace ℂ (CovariantPreLp hN μG μN ξ p) :=
  NormedSpace.ofCore (normedSpaceCore hp.out)

end CovariantPreLp

/-- **Remark ``**: for `ξ = 1`, `‖ψ‖_{(p)} = ‖ψ̃‖_{L^p(G/N, λ_{G/N})}`. -/
theorem remark_J1_p_norm_eq (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]
    {p : ℝ} (hp : 0 < p) (ψ : CovariantSpace G N 1) :
    covariantLpNorm hN μG μN p ψ =
      (eLpNorm (trivialCharEquivCc hN ψ) (ENNReal.ofReal p)
        (normalQuotientHaar hN μG μN)).toReal := by
  rw [covariantLpNorm_eq_eLpNorm hN μG μN hp ψ,
    ← eLpNorm_norm (f := ⇑(trivialCharEquivCc hN ψ))
      (hf := (trivialCharEquivCc hN ψ).continuous.aestronglyMeasurable)]
  congr 1
  refine eLpNorm_congr_ae (ae_of_all _ fun q ↦ ?_)
  induction q using QuotientGroup.induction_on with
  | H y => simp

end LpNorm

/-! ### Compact normal subgroups (`Proposition `) -/

section CompactNormal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {N : Subgroup G}

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- When `N ≤ G` is compact, every `ψ ∈ 𝒞_ξ(G, N)` has compact support on `G`, so
`𝒞_ξ(G, N) ⊆ C_c(G, ℂ)` (`main.tex` line 262). -/
theorem hasCompactSupport_of_isCompact_subgroup (hN : IsClosed (N : Set G))
    (hNc : IsCompact (N : Set G)) {ξ : PontryaginDual N} (ψ : CovariantSpace G N ξ) :
    HasCompactSupport (ψ : G → ℂ) :=
  hasCompactSupport_of_isCompact_image_quotient hNc
    (isCompact_image_tsupport_of_rightInvariant hN ψ.hasCompactQuotientSupport' ψ.norm_mul_subgroup)

/-- Embedding `𝒞_ξ(G, N) →ₗ[ℂ] C_c(G, ℂ)` when `N ≤ G` is compact. -/
@[expose] noncomputable def covariantSpaceToCcOfIsCompact (hN : IsClosed (N : Set G))
    (hNc : IsCompact (N : Set G)) (ξ : PontryaginDual N) :
    CovariantSpace G N ξ →ₗ[ℂ] C_c(G, ℂ) where
  toFun ψ := ⟨ψ.toContinuousMap, hasCompactSupport_of_isCompact_subgroup hN hNc ψ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Repaired Proposition ``** (`main.tex:255–273`; see
`README.md#formalization-notes`):
for a compact normal subgroup `N ◁ G`, `1 ≤ p < ∞`, and `ψ ∈ 𝒞_ξ(G, N)`,
`‖ψ‖_{L^p(G)}^p = λ_N(N) ‖ψ‖_{(p)}^p`, equivalently `‖ψ‖_{(p)} = λ_N(N)^{-1/p} ‖ψ‖_{L^p(G)}`. -/
theorem prop_NC_norm_p_rpow (hN : IsClosed (N : Set G)) (hNc : IsCompact (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N}
    {p : ℝ} (hp : 0 < p) (ψ : CovariantSpace G N ξ) :
    ∫ g : G, ‖ψ g‖ ^ p ∂μG = μN.real Set.univ * (covariantLpNorm hN μG μN p ψ) ^ p := by
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : CompactSpace N := isCompact_iff_compactSpace.mp hNc
  have : IsFiniteMeasure μN := ⟨isCompact_univ.measure_lt_top⟩
  have hfs_G : HasCompactSupport (ψ : G → ℂ) := hasCompactSupport_of_isCompact_subgroup hN hNc ψ
  let f : G → ℝ := fun g : G ↦ ‖ψ g‖ ^ p
  have hfc : Continuous f := Continuous.rpow_const ψ.continuous.norm fun _ ↦ Or.inr hp.le
  have hfs : HasCompactSupport f := by
    refine HasCompactSupport.intro' hfs_G (isClosed_tsupport _) fun g hg ↦ ?_
    simp [f, image_eq_zero_of_notMem_tsupport hg, Real.zero_rpow hp.ne']
  rw [← integral_normalQuotientIntegral_eq_of_hasCompactSupport hN μG μN hfc hfs,
    covariantLpNorm_rpow_eq hN μG μN hp ψ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  have hinv : ∀ (g : G) (s : N), f (g * (s : G)) = f g := fun g s ↦ by
    simp [f, ψ.norm_mul_subgroup g s]
  rw [normalQuotientIntegral_eq_const_mul_of_rightInvariant μN f hinv q]
  rfl

/-- **Repaired Proposition `` (`eq. `)** (`main.tex:258`):
`‖ψ‖_{(p)} = λ_N(N)^{-1/p} ‖ψ‖_{L^p(G)}` (correcting the exponent `+1/p` in the source). -/
theorem prop_NC_norm_p (hN : IsClosed (N : Set G)) (hNc : IsCompact (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N}
    {p : ℝ} (hp : 0 < p) (ψ : CovariantSpace G N ξ) :
    covariantLpNorm hN μG μN p ψ =
      (μN.real Set.univ) ^ (-(1 / p)) * (eLpNorm (ψ : G → ℂ) (ENNReal.ofReal p) μG).toReal := by
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : CompactSpace N := isCompact_iff_compactSpace.mp hNc
  have hposN : 0 < μN.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne (μN Set.univ)) isCompact_univ.measure_lt_top.ne
  have hLp_eq : (eLpNorm (ψ : G → ℂ) (ENNReal.ofReal p) μG).toReal =
      (∫ g : G, ‖ψ g‖ ^ p ∂μG) ^ (1 / p) := by
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    have hmem : MemLp (ψ : G → ℂ) (ENNReal.ofReal p) μG :=
      ψ.continuous.memLp_of_hasCompactSupport (hasCompactSupport_of_isCompact_subgroup hN hNc ψ)
    rw [hmem.eLpNorm_eq_integral_rpow_norm hp_ne hp_top, ENNReal.toReal_ofReal hp.le,
      ENNReal.toReal_ofReal (by positivity), one_div]
  rw [hLp_eq, prop_NC_norm_p_rpow hN hNc μG μN hp ψ,
    Real.mul_rpow hposN.le (Real.rpow_nonneg (covariantLpNorm_nonneg hN μG μN p ψ) p),
    ← Real.rpow_mul (covariantLpNorm_nonneg hN μG μN p ψ), mul_one_div_cancel hp.ne',
    Real.rpow_one, ← mul_assoc, ← Real.rpow_add hposN, neg_add_cancel, Real.rpow_zero, one_mul]

/-- **Remark (`main.tex:275–277`)**: when `N ◁ G` is compact and `λ_N` is the probability
Haar measure (`IsProbabilityMeasure μN`), `‖ψ‖_{(p)} = ‖ψ‖_{L^p(G)}`. -/
theorem remark_NC_norm_p_prob (hN : IsClosed (N : Set G)) (hNc : IsCompact (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure]
    [IsProbabilityMeasure μN] [N.Normal]
    [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N}
    {p : ℝ} (hp : 0 < p) (ψ : CovariantSpace G N ξ) :
    covariantLpNorm hN μG μN p ψ = (eLpNorm (ψ : G → ℂ) (ENNReal.ofReal p) μG).toReal := by
  rw [prop_NC_norm_p hN hNc μG μN hp ψ]
  simp

end CompactNormal

/-! ### Compiling counterexample for `` -/

section CompactNormalCounterexample

/-- Compiling non-abelian counterexample to `eq. ` (`main.tex:258`): on
`G = Multiplicative ℝ × GL (Fin 2) (ZMod 2)` modulo the compact normal subgroup
`N = {1} × GL (Fin 2) (ZMod 2)` equipped with counting Haar measure (`λ_N(N) = 6`), at `p = 1`
and trivial character `ξ = 1`, `‖ψ‖_{(1)} ≠ 6 * ‖ψ‖_{L^1(G)}`. -/
theorem counterexample_NC_norm_p :
    let _ : TopologicalSpace (GL (Fin 2) (ZMod 2)) := ⊥
    have _ : DiscreteTopology (GL (Fin 2) (ZMod 2)) := ⟨rfl⟩
    have _ : IsTopologicalGroup (GL (Fin 2) (ZMod 2)) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    let _ : MeasurableSpace (GL (Fin 2) (ZMod 2)) := ⊤
    have _ : BorelSpace (GL (Fin 2) (ZMod 2)) := ⟨borel_eq_top_of_discrete.symm⟩
    have _ : DiscreteMeasurableSpace (GL (Fin 2) (ZMod 2)) := ⟨fun _ ↦ trivial⟩
    let G := Multiplicative ℝ × GL (Fin 2) (ZMod 2)
    let N : Subgroup G := (MonoidHom.fst (Multiplicative ℝ) (GL (Fin 2) (ZMod 2))).ker
    ∃ (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
      (_ : μG.IsHaarMeasure) (_ : μN.IsHaarMeasure)
      (_ : MeasurableSpace (G ⧸ N)) (_ : BorelSpace (G ⧸ N))
      (ψ : CovariantSpace G N 1),
      IsCompact (N : Set G) ∧ (∃ a b : G, a * b ≠ b * a) ∧ (∃ s t : N, s * t ≠ t * s) ∧
      ψ ≠ 0 ∧ μN.real Set.univ = 6 ∧
      covariantLpNorm hN μG μN 1 ψ ≠
        (μN.real Set.univ) ^ (1 / (1 : ℝ)) *
          (eLpNorm (ψ : G → ℂ) (ENNReal.ofReal 1) μG).toReal := by
  intro _ _ _ _ _ _ G N
  let hN : IsClosed (N : Set G) := isClosed_singleton.preimage continuous_fst
  have hNc : IsCompact (N : Set G) :=
    ((Set.finite_range fun u : GL (Fin 2) (ZMod 2) ↦ ((1, u) : G)).subset fun x hx ↦
      ⟨x.2, Prod.ext (MonoidHom.mem_ker.mp hx).symm rfl⟩).isCompact
  let μ₁ : Measure (Multiplicative ℝ) := ((volume : Measure ℝ) : Measure (Multiplicative ℝ))
  let μG : Measure G := Measure.prod μ₁ (Measure.count : Measure (GL (Fin 2) (ZMod 2)))
  have hμ₁ : μ₁.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  have hcnt : (Measure.count : Measure (GL (Fin 2) (ZMod 2))).IsHaarMeasure :=
    Measure.count_isHaarMeasure
  have hμG : μG.IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure μ₁ (Measure.count : Measure (GL (Fin 2) (ZMod 2)))
  let kerEquiv : GL (Fin 2) (ZMod 2) ≃ₜ* N :=
    { toFun := fun u ↦ ⟨(1, u), rfl⟩
      invFun := fun s ↦ (s : G).2
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ Subtype.ext (Prod.ext s.2.symm rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl)
      continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
      continuous_invFun := continuous_snd.comp continuous_subtype_val }
  let μN : Measure N :=
    Measure.map kerEquiv (Measure.count : Measure (GL (Fin 2) (ZMod 2)))
  have hμN : μN.IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map (Measure.count : Measure (GL (Fin 2) (ZMod 2))) kerEquiv
  let _ : MeasurableSpace (G ⧸ N) := borel (G ⧸ N)
  have _ : BorelSpace (G ⧸ N) := ⟨rfl⟩
  let m₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  let m₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  let u₁ : GL (Fin 2) (ZMod 2) := ⟨m₁, m₁, by decide, by decide⟩
  let u₂ : GL (Fin 2) (ZMod 2) := ⟨m₂, m₂, by decide, by decide⟩
  have hu_ne : u₁ * u₂ ≠ u₂ * u₁ := fun heq ↦ by
    have h00 : (u₁ * u₂).val 0 0 = (u₂ * u₁).val 0 0 :=
      congrArg (fun u : GL (Fin 2) (ZMod 2) ↦ u.val 0 0) heq
    revert h00; decide
  have hs_ne : kerEquiv u₁ * kerEquiv u₂ ≠ kerEquiv u₂ * kerEquiv u₁ := fun heq ↦
    hu_ne (kerEquiv.injective (by simpa [map_mul] using heq))
  have hg_ne : ((1, u₁) : G) * (1, u₂) ≠ (1, u₂) * (1, u₁) := fun heq ↦
    hu_ne (congrArg Prod.snd heq)
  let ψFun : G → ℂ := fun g ↦ ((max (1 - |Multiplicative.toAdd g.1|) 0 : ℝ) : ℂ)
  have hψ_cont : Continuous ψFun :=
    Complex.continuous_ofReal.comp
      ((continuous_const.sub (continuous_abs.comp (continuous_toAdd.comp continuous_fst))).max
        continuous_const)
  have hψ_supp : HasCompactQuotientSupport N ψFun := by
    let B : Set G := (Multiplicative.ofAdd '' Set.Icc (-1 : ℝ) 1) ×ˢ {(1 : GL (Fin 2) (ZMod 2))}
    have hBc : IsCompact B := (isCompact_Icc.image continuous_ofAdd).prod isCompact_singleton
    refine ⟨(QuotientGroup.mk : G → G ⧸ N) '' B, hBc.image QuotientGroup.continuous_mk,
      fun x hx ↦ ?_⟩
    have hgt : 1 ≤ |Multiplicative.toAdd x.1| := by
      by_contra hlt; push Not at hlt
      apply hx
      refine ⟨(x.1, 1), ⟨⟨Multiplicative.toAdd x.1, abs_lt.mp hlt |>.imp le_of_lt le_of_lt,
        ofAdd_toAdd x.1⟩, rfl⟩, ?_⟩
      rw [QuotientGroup.eq]
      change ((x.1, (1 : GL (Fin 2) (ZMod 2))) : G)⁻¹ * x ∈ N
      rw [MonoidHom.mem_ker]
      change (((x.1, (1 : GL (Fin 2) (ZMod 2))) : G)⁻¹ * x).1 = 1
      rw [Prod.fst_mul, Prod.fst_inv, inv_mul_cancel]
    simp [ψFun, sub_nonpos.mpr hgt]
  let ψ : CovariantSpace G N 1 :=
    ⟨⟨ψFun, hψ_cont⟩, hψ_supp, fun x s ↦ by
      have hs1 : (s : G).1 = 1 := s.2
      change ψFun (x * (s : G)) = ((1 : PontryaginDual N) s : ℂ) * ψFun x
      have hmul : (x * (s : G)).1 = x.1 := by rw [Prod.fst_mul, hs1, mul_one]
      simp [ψFun, hmul]⟩
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun φ : CovariantSpace G N 1 ↦ φ 1) h0
    simp [ψ, ψFun] at h1
  have : IsFiniteMeasure (Measure.count : Measure (GL (Fin 2) (ZMod 2))) :=
    ⟨Measure.count_apply_lt_top.mpr Set.finite_univ⟩
  have hker_meas : Measurable (kerEquiv : GL (Fin 2) (ZMod 2) → N) :=
    ((continuous_const.prodMk continuous_id).subtype_mk _).measurable
  have hcard : Fintype.card (GL (Fin 2) (ZMod 2)) = 6 := by decide
  have hmassN : μN.real Set.univ = 6 := by
    dsimp only [μN]
    rw [Measure.real_def, Measure.map_apply hker_meas MeasurableSet.univ,
      Set.preimage_univ, Measure.count_apply MeasurableSet.univ]
    simp [hcard]
  have hnorm_pos : 0 < covariantLpNorm hN μG μN 1 ψ :=
    lt_of_le_of_ne (covariantLpNorm_nonneg hN μG μN 1 ψ) fun h0 ↦
      hψ_ne (covariantLpNorm_eq_zero hN μG μN one_pos h0.symm)
  refine ⟨hN, μG, μN, hμG, hμN, _, ‹BorelSpace (G ⧸ N)›, ψ, hNc, ⟨(1, u₁), (1, u₂), hg_ne⟩,
    ⟨kerEquiv u₁, kerEquiv u₂, hs_ne⟩, hψ_ne, hmassN, fun hlit ↦ ?_⟩
  have htrue := prop_NC_norm_p hN hNc μG μN one_pos ψ
  rw [hmassN] at htrue hlit
  have h1 : (6 : ℝ) ^ (-(1 / (1 : ℝ))) = 1 / 6 := by norm_num
  have h2 : (6 : ℝ) ^ (1 / (1 : ℝ)) = 6 := by norm_num
  rw [h1] at htrue
  rw [h2] at hlit
  linarith

end CompactNormalCounterexample

end

end Papers.arxiv_2103_04929
