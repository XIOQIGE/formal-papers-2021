module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2102_06898.Barycenter
public import Papers.arxiv_2102_06898.MixtureSpace

/-!
# Efficient Embeddings of Mixture Spaces into Real Vector Spaces

This module formalizes efficient embeddings of abstract mixture spaces into real vector spaces,
the canonical embedding via finitely supported signed measures modulo barycenter equivalence, unique
affine extension of mixture-preserving maps, and essential uniqueness of efficient embeddings from
McCarthy, Mikkola, and Thomas (`arXiv:2102.06898v1`, Section 4.1).

## Main declarations

* `EfficientEmbedding`: an injective affine-mixing map `e : M → V` into a real vector space whose
  pairwise differences `e x - e y` span `V`.
* `EfficientEmbedding.toMixtureHom`, `EfficientEmbedding.self`: conversion to `MixtureHom` under
  `IsModuleMixtureSpace V` and the canonical self-embedding of a vector space.
* `EfficientEmbedding.eq_pos_smul_sub`: characterization `V = {λ(e x - e y) | λ > 0, x, y ∈ M}`
  (`\eqref{eq:Vspan}`).
* `EfficientVectorSpace`, `EfficientEmbedding.canonicalEfficientEmbedding`: canonical efficient
  embedding of any mixture space `M` into a real vector space.
* `EfficientEmbedding.affineExtendOfMix`, `EfficientEmbedding.affineExtend`,
  `EfficientEmbedding.linearExtend`, `EfficientEmbedding.affineEquivMixtureHom`: unique affine
  extension and bijection `(V →ᵃ[ℝ] W) ≃ MixtureHom M W`.
* `EfficientEmbedding.equiv`: essential uniqueness `V₁ ≃ᵃ[ℝ] V₂` of efficient embeddings.

## Source correspondence

* `main.tex`:
  * Section 4.1 (lines 1560–1601): `EfficientEmbedding`, `EfficientVectorSpace`,
    `canonicalEfficientEmbedding`, `eq_pos_smul_sub` (`\eqref{eq:Vspan}`), `equiv`,
    `affineExtend`, `affineEquivMixtureHom`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval

/-- An efficient embedding of a mixture space `M` into a real vector space `V`: an injective map
sending mixtures `mix x y α` to convex combinations `(α : ℝ) • e x + (1 - (α : ℝ)) • e y` whose
differences `e x - e y` span `V`. -/
@[ext]
structure EfficientEmbedding (M V : Type*) [MixtureSpace M] [AddCommGroup V] [Module ℝ V] where
  /-- Underlying embedding function. -/
  toFun : M → V
  /-- Mixtures map to convex combinations in `V`. -/
  map_mix' : ∀ (x y : M) (α : unitInterval),
    toFun (MixtureSpace.mix x y α) = (α : ℝ) • toFun x + (1 - (α : ℝ)) • toFun y
  /-- Injectivity of the embedding. -/
  injective' : Function.Injective toFun
  /-- Differences `toFun x - toFun y` span `V`. -/
  span_sub_eq_top' : Submodule.span ℝ {v : V | ∃ x y : M, v = toFun x - toFun y} = ⊤

namespace EfficientEmbedding

section Basic

variable {M V : Type*} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]

instance : FunLike (EfficientEmbedding M V) M V where
  coe e := e.toFun
  coe_injective e₁ e₂ h := by
    cases e₁
    cases e₂
    congr

theorem injective (e : EfficientEmbedding M V) : Function.Injective e :=
  e.injective'

theorem span_sub_eq_top (e : EfficientEmbedding M V) :
    Submodule.span ℝ {v : V | ∃ x y : M, v = e x - e y} = ⊤ :=
  e.span_sub_eq_top'

@[simp, grind =]
theorem map_mix (e : EfficientEmbedding M V) (x y : M) (α : unitInterval) :
    e (MixtureSpace.mix x y α) = (α : ℝ) • e x + (1 - (α : ℝ)) • e y :=
  e.map_mix' x y α

/-- View an efficient embedding into a module-compatible mixture space as a `MixtureHom`. -/
def toMixtureHom (e : EfficientEmbedding M V) [MixtureSpace V]
    [MixtureSpace.IsModuleMixtureSpace V] : MixtureHom M V where
  toFun := e
  map_mix' x y α := by rw [e.map_mix, MixtureSpace.module_mix_eq]

@[simp]
theorem toMixtureHom_apply (e : EfficientEmbedding M V) [MixtureSpace V]
    [MixtureSpace.IsModuleMixtureSpace V] (x : M) :
    e.toMixtureHom x = e x :=
  rfl

/-- Every element of `V` has the form `λ • (e x - e y)` for some `λ > 0` and `x, y ∈ M`
(`\eqref{eq:Vspan}`). -/
theorem eq_pos_smul_sub (e : EfficientEmbedding M V) (v : V) :
    ∃ l : ℝ, 0 < l ∧ ∃ x y : M, v = l • (e x - e y) := by
  have hv : v ∈ Submodule.span ℝ {w : V | ∃ x y : M, w = e x - e y} := by
    rw [e.span_sub_eq_top]
    trivial
  induction hv using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨x, y, rfl⟩
    exact ⟨1, one_pos, x, y, by simp⟩
  | zero =>
    obtain ⟨x₀⟩ := MixtureSpace.nonempty (M := M)
    exact ⟨1, one_pos, x₀, x₀, by simp⟩
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨l₁, hl₁, x₁, y₁, rfl⟩
    rcases ih₂ with ⟨l₂, hl₂, x₂, y₂, rfl⟩
    have hl12 : 0 < l₁ + l₂ := add_pos hl₁ hl₂
    let α : unitInterval := ⟨l₁ / (l₁ + l₂),
      ⟨div_nonneg hl₁.le hl12.le, (div_le_one hl12).mpr (le_add_of_nonneg_right hl₂.le)⟩⟩
    refine ⟨l₁ + l₂, hl12, MixtureSpace.mix x₁ x₂ α, MixtureSpace.mix y₁ y₂ α, ?_⟩
    rw [e.map_mix x₁ x₂ α, e.map_mix y₁ y₂ α]
    have h1 : (l₁ + l₂) * (α : ℝ) = l₁ := by
      change (l₁ + l₂) * (l₁ / (l₁ + l₂)) = l₁
      field_simp [hl12.ne']
    have h2 : (l₁ + l₂) * (1 - (α : ℝ)) = l₂ := by
      change (l₁ + l₂) * (1 - l₁ / (l₁ + l₂)) = l₂
      field_simp [hl12.ne']
      ring
    simp only [smul_sub, smul_add, smul_smul, h1, h2]
    abel
  | smul c u _ ih =>
    rcases ih with ⟨l, hl, x, y, rfl⟩
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · refine ⟨(-c) * l, mul_pos (neg_pos.mpr hc) hl, y, x, ?_⟩
      have hmul : c * l = -((-c) * l) := by ring
      rw [smul_smul, hmul, neg_smul, ← smul_neg, neg_sub]
    · obtain ⟨x₀⟩ := MixtureSpace.nonempty (M := M)
      exact ⟨1, one_pos, x₀, x₀, by simp⟩
    · exact ⟨c * l, mul_pos hc hl, x, y, by rw [smul_smul]⟩

end Basic

section Self

/-- Any module-compatible real vector space is efficiently embedded into itself by the identity
map. -/
def self (V : Type*) [AddCommGroup V] [Module ℝ V] [MixtureSpace V]
    [MixtureSpace.IsModuleMixtureSpace V] : EfficientEmbedding V V where
  toFun v := v
  map_mix' x y α := MixtureSpace.module_mix_eq x y α
  injective' := Function.injective_id
  span_sub_eq_top' := by
    rw [eq_top_iff]
    intro v _
    exact Submodule.subset_span ⟨v, 0, by simp⟩

@[simp]
theorem self_apply (V : Type*) [AddCommGroup V] [Module ℝ V] [MixtureSpace V]
    [MixtureSpace.IsModuleMixtureSpace V] (v : V) :
    self V v = v :=
  rfl

end Self

section Canonical

/-- Total signed mass functional on `M →₀ ℝ`. -/
noncomputable def massFunctional (M : Type*) : (M →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun _ : M ↦ (1 : ℝ))

private theorem massFunctional_apply {M : Type*} (f : M →₀ ℝ) :
    massFunctional M f = f.sum (fun _ r ↦ r) := by
  simp [massFunctional, Finsupp.linearCombination_apply]

/-- Linear subspace of `M →₀ ℝ` spanned by differences `p - q` of finitely supported probability
measures with equal barycenter. -/
noncomputable def barycenterKernel (M : Type*) [MixtureSpace M] :
    Submodule ℝ (M →₀ ℝ) :=
  Submodule.span ℝ {v : M →₀ ℝ |
    ∃ p q : Convexity.StdSimplex ℝ M,
      MixtureSpace.barycenter p = MixtureSpace.barycenter q ∧ v = p.weights - q.weights}

private theorem exists_stdSimplex_sub_of_mem_barycenterKernel (M : Type*) [MixtureSpace M]
    {v : M →₀ ℝ} (hv : v ∈ barycenterKernel M) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ p q : Convexity.StdSimplex ℝ M,
      MixtureSpace.barycenter p = MixtureSpace.barycenter q ∧ v = c • (p.weights - q.weights) := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨p, q, hbar, rfl⟩
    exact ⟨1, zero_le_one, p, q, hbar, (one_smul ℝ _).symm⟩
  | zero =>
    obtain ⟨x₀⟩ := MixtureSpace.nonempty (M := M)
    exact ⟨0, le_rfl, Convexity.StdSimplex.single x₀, Convexity.StdSimplex.single x₀,
      rfl, (zero_smul ℝ _).symm⟩
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, hc₁, p₁, q₁, hbar₁, rfl⟩
    rcases ih₂ with ⟨c₂, hc₂, p₂, q₂, hbar₂, rfl⟩
    by_cases hsum : c₁ + c₂ = 0
    · have hc10 : c₁ = 0 := by linarith
      have hc20 : c₂ = 0 := by linarith
      subst hc10 hc20
      exact ⟨0, le_rfl, p₁, q₁, hbar₁, by simp⟩
    · have hpos : 0 < c₁ + c₂ := lt_of_le_of_ne (add_nonneg hc₁ hc₂) (Ne.symm hsum)
      let α : unitInterval := ⟨c₁ / (c₁ + c₂),
        ⟨div_nonneg hc₁ hpos.le, (div_le_one hpos).mpr (le_add_of_nonneg_right hc₂)⟩⟩
      refine ⟨c₁ + c₂, hpos.le, MixtureSpace.mix p₁ p₂ α, MixtureSpace.mix q₁ q₂ α, ?_, ?_⟩
      · rw [MixtureSpace.barycenter_mix, MixtureSpace.barycenter_mix, hbar₁, hbar₂]
      · ext x
        change c₁ * (p₁.weights x - q₁.weights x) + c₂ * (p₂.weights x - q₂.weights x) =
          (c₁ + c₂) *
            ((MixtureSpace.mix p₁ p₂ α).weights x - (MixtureSpace.mix q₁ q₂ α).weights x)
        rw [MixtureSpace.stdSimplex_mix_apply, MixtureSpace.stdSimplex_mix_apply]
        have h1 : (c₁ + c₂) * (α : ℝ) = c₁ := by
          change (c₁ + c₂) * (c₁ / (c₁ + c₂)) = c₁
          field_simp [hpos.ne']
        have h2 : (c₁ + c₂) * (1 - (α : ℝ)) = c₂ := by
          change (c₁ + c₂) * (1 - c₁ / (c₁ + c₂)) = c₂
          field_simp [hpos.ne']
          ring
        calc c₁ * (p₁.weights x - q₁.weights x) + c₂ * (p₂.weights x - q₂.weights x)
            = ((c₁ + c₂) * (α : ℝ)) * (p₁.weights x - q₁.weights x) +
                ((c₁ + c₂) * (1 - (α : ℝ))) * (p₂.weights x - q₂.weights x) := by rw [h1, h2]
          _ = (c₁ + c₂) * (((α : ℝ) * p₁.weights x + (1 - (α : ℝ)) * p₂.weights x) -
                ((α : ℝ) * q₁.weights x + (1 - (α : ℝ)) * q₂.weights x)) := by ring
  | smul a u _ ih =>
    rcases ih with ⟨c, hc, p, q, hbar, rfl⟩
    by_cases ha : 0 ≤ a
    · exact ⟨a * c, mul_nonneg ha hc, p, q, hbar, by rw [smul_smul]⟩
    · have ha_neg : 0 ≤ -a := neg_nonneg.mpr (le_of_not_ge ha)
      refine ⟨(-a) * c, mul_nonneg ha_neg hc, q, p, hbar.symm, ?_⟩
      have hmul : a * c = -((-a) * c) := by ring
      rw [smul_smul, hmul, neg_smul, ← smul_neg, neg_sub]

/-- Pullback of `barycenterKernel M` into the zero-mass subspace `ker (massFunctional M)`. -/
noncomputable def canonKernelSub (M : Type*) [MixtureSpace M] :
    Submodule ℝ (LinearMap.ker (massFunctional M)) :=
  (barycenterKernel M).comap (LinearMap.ker (massFunctional M)).subtype

/-- Canonical real vector space into which a mixture space `M` embeds efficiently. -/
noncomputable abbrev EfficientVectorSpace (M : Type*) [MixtureSpace M] : Type _ :=
  (LinearMap.ker (massFunctional M)) ⧸ canonKernelSub M

/-- Indicator difference `single x 1 - single y 1` lies in the kernel of `massFunctional`. -/
theorem sub_single_mem_ker_mass (M : Type*) (x y : M) :
    let _ := Classical.decEq M
    Finsupp.single x (1 : ℝ) - Finsupp.single y (1 : ℝ) ∈ LinearMap.ker (massFunctional M) := by
  classical
  rw [LinearMap.mem_ker, map_sub, massFunctional_apply, massFunctional_apply,
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, sub_self]

/-- Canonical efficient embedding of a mixture space `M` into `EfficientVectorSpace M`. -/
noncomputable def canonicalEfficientEmbedding (M : Type*) [MixtureSpace M] :
    EfficientEmbedding M (EfficientVectorSpace M) :=
  let _ := Classical.decEq M
  let x₀ : M := Classical.arbitrary M
  { toFun := fun x ↦ Submodule.Quotient.mk
      ⟨Finsupp.single x (1 : ℝ) - Finsupp.single x₀ (1 : ℝ), sub_single_mem_ker_mass M x x₀⟩
    map_mix' := fun x y α ↦ by
      rw [← sub_eq_zero]
      have hsub : (⟨Finsupp.single (MixtureSpace.mix x y α) (1 : ℝ) -
            Finsupp.single x₀ (1 : ℝ), sub_single_mem_ker_mass M _ x₀⟩ :
            LinearMap.ker (massFunctional M)) -
          ((α : ℝ) • ⟨Finsupp.single x (1 : ℝ) - Finsupp.single x₀ (1 : ℝ),
            sub_single_mem_ker_mass M x x₀⟩ +
          (1 - (α : ℝ)) • ⟨Finsupp.single y (1 : ℝ) - Finsupp.single x₀ (1 : ℝ),
            sub_single_mem_ker_mass M y x₀⟩) ∈ canonKernelSub M := by
        rw [canonKernelSub, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
          Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
        have hval : (Finsupp.single (MixtureSpace.mix x y α) (1 : ℝ) -
            Finsupp.single x₀ (1 : ℝ)) -
            ((α : ℝ) • (Finsupp.single x (1 : ℝ) - Finsupp.single x₀ (1 : ℝ)) +
            (1 - (α : ℝ)) • (Finsupp.single y (1 : ℝ) - Finsupp.single x₀ (1 : ℝ))) =
            (Convexity.StdSimplex.single (R := ℝ) (MixtureSpace.mix x y α)).weights -
            (MixtureSpace.mix (Convexity.StdSimplex.single (R := ℝ) x)
              (Convexity.StdSimplex.single (R := ℝ) y) α).weights := by
          ext z
          simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, MixtureSpace.stdSimplex_mix_apply,
            Convexity.StdSimplex.weights_single]
          ring
        rw [hval]
        refine Submodule.subset_span ⟨Convexity.StdSimplex.single (MixtureSpace.mix x y α),
          MixtureSpace.mix (Convexity.StdSimplex.single x)
            (Convexity.StdSimplex.single y) α, ?_, rfl⟩
        rw [MixtureSpace.barycenter_single, MixtureSpace.barycenter_mix,
          MixtureSpace.barycenter_single, MixtureSpace.barycenter_single]
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      exact hsub
    injective' := fun x y hxy ↦ by
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
        canonKernelSub, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub] at hxy
      have hker : Finsupp.single x (1 : ℝ) - Finsupp.single y (1 : ℝ) ∈ barycenterKernel M := by
        have heq : (Finsupp.single x (1 : ℝ) - Finsupp.single x₀ (1 : ℝ)) -
            (Finsupp.single y (1 : ℝ) - Finsupp.single x₀ (1 : ℝ)) =
            Finsupp.single x (1 : ℝ) - Finsupp.single y (1 : ℝ) := by
          abel
        rwa [heq] at hxy
      rcases exists_stdSimplex_sub_of_mem_barycenterKernel M hker with
        ⟨c, hc, p, q, hbar, hdiff⟩
      have hsum_eq : Finsupp.single x (1 : ℝ) + c • q.weights =
          Finsupp.single y (1 : ℝ) + c • p.weights := by
        have h1 : Finsupp.single x (1 : ℝ) - Finsupp.single y (1 : ℝ) =
            c • p.weights - c • q.weights := by
          rw [hdiff, smul_sub]
        exact (sub_eq_sub_iff_add_eq_add.mp h1).trans (add_comm _ _)
      have h1c : 0 < 1 + c := by linarith
      let β : unitInterval := ⟨1 / (1 + c),
        ⟨one_div_nonneg.mpr h1c.le, (div_le_one h1c).mpr (by linarith)⟩⟩
      have hβ0 : β ≠ 0 := by
        intro h
        have hv : ((β : unitInterval) : ℝ) = 0 := congrArg Subtype.val h
        change 1 / (1 + c) = 0 at hv
        exact div_ne_zero one_ne_zero h1c.ne' hv
      have hmix_eq : MixtureSpace.mix (Convexity.StdSimplex.single x) q β =
          MixtureSpace.mix (Convexity.StdSimplex.single y) p β := by
        ext z
        rw [MixtureSpace.stdSimplex_mix_apply, MixtureSpace.stdSimplex_mix_apply,
          Convexity.StdSimplex.weights_single, Convexity.StdSimplex.weights_single]
        have h1β : 1 - (β : ℝ) = c / (1 + c) := by
          change 1 - 1 / (1 + c) = c / (1 + c)
          field_simp [h1c.ne']
          ring
        have hβval : (β : ℝ) = 1 / (1 + c) := rfl
        rw [hβval, h1β]
        have hz := congrArg (fun f : M →₀ ℝ ↦ f z) hsum_eq
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hz
        calc (1 / (1 + c)) * Finsupp.single x (1 : ℝ) z + (c / (1 + c)) * q.weights z
            = (1 / (1 + c)) * (Finsupp.single x (1 : ℝ) z + c * q.weights z) := by ring
          _ = (1 / (1 + c)) * (Finsupp.single y (1 : ℝ) z + c * p.weights z) := by rw [hz]
          _ = (1 / (1 + c)) * Finsupp.single y (1 : ℝ) z + (c / (1 + c)) * p.weights z := by ring
      have hbar_mix := congrArg MixtureSpace.barycenter hmix_eq
      rw [MixtureSpace.barycenter_mix, MixtureSpace.barycenter_mix,
        MixtureSpace.barycenter_single, MixtureSpace.barycenter_single, ← hbar] at hbar_mix
      exact MixtureSpace.mix_left_cancel x y (MixtureSpace.barycenter p) β hβ0 hbar_mix
    span_sub_eq_top' := by
      rw [eq_top_iff]
      rintro ⟨f, hf⟩ _
      have hf0 : f.sum (fun _ r ↦ r) = 0 := by
        rwa [LinearMap.mem_ker, massFunctional_apply] at hf
      have hf_eq :
          f = f.sum (fun x r ↦ r • (Finsupp.single x (1 : ℝ) - Finsupp.single x₀ (1 : ℝ))) := by
        simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib]
        have h1 : (∑ x ∈ f.support, f x • Finsupp.single x (1 : ℝ)) = f := by
          ext z
          simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
            Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          by_cases hz : z ∈ f.support
          · simp [Finset.sum_ite_eq', hz]
          · simp [Finset.sum_ite_eq', hz, Finsupp.notMem_support_iff.mp hz]
        have h2 : (∑ x ∈ f.support, f x • Finsupp.single x₀ (1 : ℝ)) = 0 := by
          rw [← Finset.sum_smul]
          change (f.sum (fun _ r ↦ r)) • Finsupp.single x₀ (1 : ℝ) = 0
          rw [hf0, zero_smul]
        rw [h1, h2, sub_zero]
      have hker_eq : (⟨f, hf⟩ : LinearMap.ker (massFunctional M)) =
          f.sum (fun x r ↦ r • (⟨Finsupp.single x (1 : ℝ) - Finsupp.single x₀ (1 : ℝ),
            sub_single_mem_ker_mass M x x₀⟩ : LinearMap.ker (massFunctional M))) := by
        ext z
        simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul,
          Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        nth_rw 1 [hf_eq]
        simp [Finsupp.sum]
      change (canonKernelSub M).mkQ ⟨f, hf⟩ ∈ _
      rw [hker_eq]
      simp only [Finsupp.sum, map_sum, map_smul]
      refine Submodule.sum_mem _ fun x _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, x₀, ?_⟩)
      have h0 : (⟨Finsupp.single x₀ (1 : ℝ) - Finsupp.single x₀ (1 : ℝ),
          sub_single_mem_ker_mass M x₀ x₀⟩ : LinearMap.ker (massFunctional M)) = 0 := by
        ext z
        simp
      rw [h0, Submodule.Quotient.mk_zero, sub_zero]
      rfl }

private noncomputable def canonicalLinearExtend (M : Type*) [MixtureSpace M]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : M → W)
    (hf : ∀ (x y : M) (α : unitInterval),
      f (MixtureSpace.mix x y α) = (α : ℝ) • f x + (1 - (α : ℝ)) • f y) :
    EfficientVectorSpace M →ₗ[ℝ] W :=
  let _ := Classical.decEq M
  let x₀ : M := Classical.arbitrary M
  let Φ : (M →₀ ℝ) →ₗ[ℝ] W := Finsupp.linearCombination ℝ (fun x ↦ f x - f x₀)
  let Φ₀ : LinearMap.ker (massFunctional M) →ₗ[ℝ] W :=
    Φ.comp (LinearMap.ker (massFunctional M)).subtype
  (canonKernelSub M).liftQ Φ₀ (by
    rintro ⟨v, _⟩ hv
    rw [canonKernelSub, Submodule.mem_comap] at hv
    change Φ v = 0
    have hker : barycenterKernel M ≤ LinearMap.ker Φ := by
      rw [barycenterKernel, Submodule.span_le]
      rintro w ⟨p, q, hbar, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
      have hΦ : ∀ s : Convexity.StdSimplex ℝ M,
          Φ s.weights = f (MixtureSpace.barycenter s) - f x₀ := by
        intro s
        simp only [Φ, Finsupp.linearCombination_apply, Finsupp.sum, smul_sub,
          Finset.sum_sub_distrib]
        rw [MixtureSpace.map_barycenter_linear f hf s]
        have hs1 : ∑ x ∈ s.weights.support, s.weights x • f x₀ = f x₀ := by
          rw [← Finset.sum_smul]
          have hsum : s.weights.sum (fun _ r ↦ r) = 1 := s.total
          change (s.weights.sum fun _ r ↦ r) • f x₀ = f x₀
          rw [hsum, one_smul]
        rw [hs1]
        rfl
      rw [hΦ p, hΦ q, hbar, sub_self]
    exact hker hv)

private theorem canonicalLinearExtend_sub (M : Type*) [MixtureSpace M]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : M → W)
    (hf : ∀ (x y : M) (α : unitInterval),
      f (MixtureSpace.mix x y α) = (α : ℝ) • f x + (1 - (α : ℝ)) • f y)
    (x y : M) :
    canonicalLinearExtend M f hf
      (canonicalEfficientEmbedding M x - canonicalEfficientEmbedding M y) = f x - f y := by
  classical
  let x₀ : M := Classical.arbitrary M
  change (canonKernelSub M).liftQ _ _
    (Submodule.Quotient.mk ⟨Finsupp.single x (1 : ℝ) - Finsupp.single x₀ (1 : ℝ), _⟩ -
     Submodule.Quotient.mk ⟨Finsupp.single y (1 : ℝ) - Finsupp.single x₀ (1 : ℝ), _⟩) =
    f x - f y
  rw [← Submodule.Quotient.mk_sub, Submodule.liftQ_apply]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.linearCombination_apply,
    map_sub, Finsupp.sum_single_index, zero_smul, one_smul]
  abel

end Canonical

section Extensions

variable {M V : Type*} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]

/-- Existence and uniqueness of an affine extension `V →ᵃ[ℝ] W` of any affine-mixing map
`f : M → W` along an efficient embedding `e : EfficientEmbedding M V`. -/
theorem affineExtendOfMix_exists_unique (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : M → W)
    (hf : ∀ (x y : M) (α : unitInterval),
      f (MixtureSpace.mix x y α) = (α : ℝ) • f x + (1 - (α : ℝ)) • f y) :
    ∃! F : V →ᵃ[ℝ] W, ∀ x : M, F (e x) = f x := by
  let c := canonicalEfficientEmbedding M
  let Lc : EfficientVectorSpace M →ₗ[ℝ] V := canonicalLinearExtend M e e.map_mix
  have hLc_sub : ∀ x y : M, Lc (c x - c y) = e x - e y :=
    canonicalLinearExtend_sub M e e.map_mix
  have hLc_bij : Function.Bijective Lc := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro u hu
      rcases c.eq_pos_smul_sub u with ⟨l, hl, x, y, rfl⟩
      rw [map_smul, hLc_sub, smul_eq_zero] at hu
      rcases hu with hl0 | hxy
      · exact absurd hl0 hl.ne'
      · have hexy : e x = e y := sub_eq_zero.mp hxy
        have hxy' : x = y := e.injective hexy
        subst hxy'
        simp
    · rw [← LinearMap.range_eq_top, eq_top_iff, ← e.span_sub_eq_top, Submodule.span_le]
      rintro v ⟨x, y, rfl⟩
      exact ⟨c x - c y, hLc_sub x y⟩
  let iso : EfficientVectorSpace M ≃ₗ[ℝ] V := LinearEquiv.ofBijective Lc hLc_bij
  let Lf : EfficientVectorSpace M →ₗ[ℝ] W := canonicalLinearExtend M f hf
  have hLf_sub : ∀ x y : M, Lf (c x - c y) = f x - f y := canonicalLinearExtend_sub M f hf
  let L : V →ₗ[ℝ] W := Lf.comp iso.symm.toLinearMap
  have hL_sub : ∀ x y : M, L (e x - e y) = f x - f y := by
    intro x y
    have h1 : iso (c x - c y) = e x - e y := hLc_sub x y
    have h2 : iso.symm (e x - e y) = c x - c y := iso.symm_apply_eq.mpr h1.symm
    change Lf (iso.symm (e x - e y)) = f x - f y
    rw [h2, hLf_sub]
  obtain ⟨x₀⟩ := MixtureSpace.nonempty (M := M)
  let F : V →ᵃ[ℝ] W :=
    { toFun := fun v ↦ L (v - e x₀) + f x₀
      linear := L
      map_vadd' := fun p v ↦ by
        change L ((v +ᵥ p) - e x₀) + f x₀ = L v +ᵥ (L (p - e x₀) + f x₀)
        rw [vadd_eq_add, vadd_eq_add, add_sub_assoc, map_add]
        abel }
  refine ⟨F, fun x ↦ ?_, fun G hG ↦ ?_⟩
  · change L (e x - e x₀) + f x₀ = f x
    rw [hL_sub, sub_add_cancel]
  · ext v
    obtain ⟨x, y, l, hl, rfl⟩ : ∃ x y : M, ∃ l : ℝ, 0 < l ∧ v = l • (e x - e y) := by
      rcases e.eq_pos_smul_sub v with ⟨l, hl, x, y, rfl⟩
      exact ⟨x, y, l, hl, rfl⟩
    have hFG : ∀ z : M, G (e z) = F (e z) := by
      intro z
      rw [hG z]
      change f z = L (e z - e x₀) + f x₀
      rw [hL_sub, sub_add_cancel]
    have hlinG : G.linear (l • (e x - e y)) = F.linear (l • (e x - e y)) := by
      rw [map_smul, map_smul, ← vsub_eq_sub (e x) (e y), AffineMap.linear_apply_vsub,
        AffineMap.linear_apply_vsub, vsub_eq_sub, vsub_eq_sub, hFG x, hFG y]
    have hv0 : l • (e x - e y) = (l • (e x - e y) -ᵥ e x₀) +ᵥ e x₀ :=
      (vsub_vadd (l • (e x - e y)) (e x₀)).symm
    rw [hv0, G.map_vadd, F.map_vadd, hFG x₀]
    congr 1
    rw [vsub_eq_sub, sub_eq_add_neg, map_add, map_add, map_neg, map_neg, hlinG]
    have hlin_ex0 : G.linear (e x₀) = F.linear (e x₀) := by
      rcases e.eq_pos_smul_sub (e x₀) with ⟨l', _, x', y', heq⟩
      rw [heq, map_smul, map_smul, ← vsub_eq_sub (e x') (e y'), AffineMap.linear_apply_vsub,
        AffineMap.linear_apply_vsub, vsub_eq_sub, vsub_eq_sub, hFG x', hFG y']
    rw [hlin_ex0]

/-- Unique affine extension `V →ᵃ[ℝ] W` of an affine-mixing map `f : M → W` along
`e : EfficientEmbedding M V`. -/
noncomputable def affineExtendOfMix (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : M → W)
    (hf : ∀ (x y : M) (α : unitInterval),
      f (MixtureSpace.mix x y α) = (α : ℝ) • f x + (1 - (α : ℝ)) • f y) :
    V →ᵃ[ℝ] W :=
  Classical.choose (affineExtendOfMix_exists_unique e f hf)

@[simp]
theorem affineExtendOfMix_apply (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : M → W)
    (hf : ∀ (x y : M) (α : unitInterval),
      f (MixtureSpace.mix x y α) = (α : ℝ) • f x + (1 - (α : ℝ)) • f y)
    (x : M) :
    e.affineExtendOfMix f hf (e x) = f x :=
  (Classical.choose_spec (affineExtendOfMix_exists_unique e f hf)).1 x

theorem affineExtendOfMix_unique (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : M → W)
    (hf : ∀ (x y : M) (α : unitInterval),
      f (MixtureSpace.mix x y α) = (α : ℝ) • f x + (1 - (α : ℝ)) • f y)
    (G : V →ᵃ[ℝ] W) (hG : ∀ x : M, G (e x) = f x) :
    G = e.affineExtendOfMix f hf :=
  (Classical.choose_spec (affineExtendOfMix_exists_unique e f hf)).2 G hG

/-- Unique affine extension `V →ᵃ[ℝ] W` of a mixture homomorphism `f : MixtureHom M W` into a
module-compatible mixture space `W`. -/
noncomputable def affineExtend (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [MixtureSpace W] [MixtureSpace.IsModuleMixtureSpace W]
    (f : MixtureHom M W) : V →ᵃ[ℝ] W :=
  e.affineExtendOfMix f (fun x y α ↦ by rw [f.map_mix, MixtureSpace.module_mix_eq])

@[simp]
theorem affineExtend_apply (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [MixtureSpace W] [MixtureSpace.IsModuleMixtureSpace W]
    (f : MixtureHom M W) (x : M) :
    e.affineExtend f (e x) = f x :=
  e.affineExtendOfMix_apply f _ x

theorem affineExtend_unique (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [MixtureSpace W] [MixtureSpace.IsModuleMixtureSpace W]
    (f : MixtureHom M W) (G : V →ᵃ[ℝ] W) (hG : ∀ x : M, G (e x) = f x) :
    G = e.affineExtend f :=
  e.affineExtendOfMix_unique f _ G hG

/-- Linear part of `e.affineExtendOfMix f hf`. -/
noncomputable def linearExtendOfMix (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : M → W)
    (hf : ∀ (x y : M) (α : unitInterval),
      f (MixtureSpace.mix x y α) = (α : ℝ) • f x + (1 - (α : ℝ)) • f y) :
    V →ₗ[ℝ] W :=
  (e.affineExtendOfMix f hf).linear

@[simp]
theorem linearExtendOfMix_sub (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : M → W)
    (hf : ∀ (x y : M) (α : unitInterval),
      f (MixtureSpace.mix x y α) = (α : ℝ) • f x + (1 - (α : ℝ)) • f y)
    (x y : M) :
    e.linearExtendOfMix f hf (e x - e y) = f x - f y := by
  change (e.affineExtendOfMix f hf).linear (e x -ᵥ e y) = f x - f y
  rw [AffineMap.linear_apply_vsub, vsub_eq_sub, e.affineExtendOfMix_apply,
    e.affineExtendOfMix_apply]

/-- Linear part of `e.affineExtend f`. -/
noncomputable def linearExtend (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [MixtureSpace W] [MixtureSpace.IsModuleMixtureSpace W]
    (f : MixtureHom M W) : V →ₗ[ℝ] W :=
  (e.affineExtend f).linear

@[simp]
theorem linearExtend_sub (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [MixtureSpace W] [MixtureSpace.IsModuleMixtureSpace W]
    (f : MixtureHom M W) (x y : M) :
    e.linearExtend f (e x - e y) = f x - f y := by
  change (e.affineExtend f).linear (e x -ᵥ e y) = f x - f y
  rw [AffineMap.linear_apply_vsub, vsub_eq_sub, e.affineExtend_apply, e.affineExtend_apply]

theorem linearExtend_apply_eq_sub (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [MixtureSpace W] [MixtureSpace.IsModuleMixtureSpace W]
    (f : MixtureHom M W) (v : V) :
    e.linearExtend f v = e.affineExtend f v - e.affineExtend f 0 := by
  have hv0 : v = (v -ᵥ 0) +ᵥ (0 : V) := (vsub_vadd v (0 : V)).symm
  change (e.affineExtend f).linear v = e.affineExtend f v - e.affineExtend f 0
  nth_rw 2 [hv0]
  rw [(e.affineExtend f).map_vadd, vsub_eq_sub, sub_zero, vadd_eq_add, add_sub_cancel_right]

/-- One-to-one correspondence between affine maps `V →ᵃ[ℝ] W` and mixture homomorphisms
`MixtureHom M W` via restriction along `e` and `e.affineExtend`. -/
noncomputable def affineEquivMixtureHom (e : EfficientEmbedding M V)
    (W : Type*) [AddCommGroup W] [Module ℝ W]
    [MixtureSpace W] [MixtureSpace.IsModuleMixtureSpace W] :
    (V →ᵃ[ℝ] W) ≃ MixtureHom M W where
  toFun G :=
    { toFun := fun x ↦ G (e x)
      map_mix' := fun x y α ↦ by
        rw [e.map_mix, MixtureSpace.module_mix_eq]
        have h := AffineMap.apply_lineMap (k := ℝ) G (e y) (e x) (α : ℝ)
        simp only [AffineMap.lineMap_apply_module] at h
        rw [add_comm ((α : ℝ) • e x), add_comm ((α : ℝ) • G (e x))]
        exact h }
  invFun f := e.affineExtend f
  left_inv G := (e.affineExtend_unique _ G (fun _ ↦ rfl)).symm
  right_inv f := by
    ext x
    exact e.affineExtend_apply f x

@[simp]
theorem affineEquivMixtureHom_apply (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [MixtureSpace W] [MixtureSpace.IsModuleMixtureSpace W]
    (G : V →ᵃ[ℝ] W) (x : M) :
    e.affineEquivMixtureHom W G x = G (e x) :=
  rfl

@[simp]
theorem affineEquivMixtureHom_symm_apply (e : EfficientEmbedding M V)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [MixtureSpace W] [MixtureSpace.IsModuleMixtureSpace W]
    (f : MixtureHom M W) :
    (e.affineEquivMixtureHom W).symm f = e.affineExtend f :=
  rfl

/-- Essential uniqueness of efficient embeddings: any two efficient embeddings `e₁ : M → V₁` and
`e₂ : M → V₂` are related by a unique affine isomorphism `V₁ ≃ᵃ[ℝ] V₂` fixing `M`. -/
noncomputable def equiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (e₁ : EfficientEmbedding M V₁) (e₂ : EfficientEmbedding M V₂) : V₁ ≃ᵃ[ℝ] V₂ :=
  let F₁₂ := e₁.affineExtendOfMix e₂ e₂.map_mix
  let F₂₁ := e₂.affineExtendOfMix e₁ e₁.map_mix
  have h12 : F₂₁.comp F₁₂ = AffineMap.id ℝ V₁ :=
    (e₁.affineExtendOfMix_unique e₁ e₁.map_mix (F₂₁.comp F₁₂) fun x ↦ by
      change (e₂.affineExtendOfMix e₁ e₁.map_mix) (e₁.affineExtendOfMix e₂ e₂.map_mix (e₁ x)) =
        e₁ x
      rw [e₁.affineExtendOfMix_apply, e₂.affineExtendOfMix_apply]).trans
      (e₁.affineExtendOfMix_unique e₁ e₁.map_mix (AffineMap.id ℝ V₁) fun _ ↦ rfl).symm
  have h21 : F₁₂.comp F₂₁ = AffineMap.id ℝ V₂ :=
    (e₂.affineExtendOfMix_unique e₂ e₂.map_mix (F₁₂.comp F₂₁) fun x ↦ by
      change (e₁.affineExtendOfMix e₂ e₂.map_mix) (e₂.affineExtendOfMix e₁ e₁.map_mix (e₂ x)) =
        e₂ x
      rw [e₂.affineExtendOfMix_apply, e₁.affineExtendOfMix_apply]).trans
      (e₂.affineExtendOfMix_unique e₂ e₂.map_mix (AffineMap.id ℝ V₂) fun _ ↦ rfl).symm
  { toFun := F₁₂
    invFun := F₂₁
    left_inv := DFunLike.congr_fun h12
    right_inv := DFunLike.congr_fun h21
    linear :=
      { toFun := F₁₂.linear
        invFun := F₂₁.linear
        left_inv := fun v ↦ DFunLike.congr_fun (congrArg AffineMap.linear h12) v
        right_inv := fun v ↦ DFunLike.congr_fun (congrArg AffineMap.linear h21) v
        map_add' := F₁₂.linear.map_add
        map_smul' := F₁₂.linear.map_smul }
    map_vadd' := F₁₂.map_vadd }

@[simp]
theorem equiv_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (e₁ : EfficientEmbedding M V₁) (e₂ : EfficientEmbedding M V₂) (x : M) :
    e₁.equiv e₂ (e₁ x) = e₂ x :=
  e₁.affineExtendOfMix_apply e₂ e₂.map_mix x

@[simp]
theorem equiv_symm_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (e₁ : EfficientEmbedding M V₁) (e₂ : EfficientEmbedding M V₂) (x : M) :
    (e₁.equiv e₂).symm (e₂ x) = e₁ x :=
  e₂.affineExtendOfMix_apply e₁ e₁.map_mix x

theorem equiv_unique {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (e₁ : EfficientEmbedding M V₁) (e₂ : EfficientEmbedding M V₂)
    (Φ : V₁ →ᵃ[ℝ] V₂) (hΦ : ∀ x : M, Φ (e₁ x) = e₂ x) :
    Φ = (e₁.equiv e₂ : V₁ →ᵃ[ℝ] V₂) :=
  e₁.affineExtendOfMix_unique e₂ e₂.map_mix Φ hΦ

end Extensions

end EfficientEmbedding

end Papers.arxiv_2102_06898
