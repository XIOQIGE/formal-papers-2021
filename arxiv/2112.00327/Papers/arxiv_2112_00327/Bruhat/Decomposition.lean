module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2112_00327.Bruhat.RelativePosition

import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Module-Level Bruhat Decompositions for Well-Ordered Flags

This module formalizes under standard Lean axioms the `GL(M)` action on poset filtrations and
well-ordered flags, basis flags, transitivity on successively free flags, relative-position orbits,
and the flag and general linear Bruhat decompositions from Nathaniel Gallup, *Well-Ordered Flag
Spaces as Functors of Points* (`arXiv:2112.00327v1`, Subsections 8.1, 8.2, and module-level 8.3).

## Main declarations & source correspondence
- **Subsection 8.1**: `Submodule.PosetFiltration.instMulActionLinearEquiv`,
  `Module.IFlag.instMulActionLinearEquiv`, `Module.Basis.toIFlag`, `exists_linearEquiv_smul_eq`,
  `exists_linearEquiv_smul_eq_of_isSuccessivelyFree`, `relPosEquiv_smul`, `crpFreeOrbitEquivPerm`,
  `flagPairOrbitEquivPerm`, `isEmpty_crpFree_nat`, `isEmpty_crpFree_of_subsingleton_ring`.
- **Subsection 8.2**: `CRPWith`, `flagStabilizer`, `bruhatDecompositionEquivPerm`,
  `bruhatDecompositionVectorSpaceOfBasis`, `bruhatDecompositionVectorSpace`.
- **Subsection 8.3**: `glRelativeSet`,
  `generalLinearBruhatEquivPerm`, `generalLinearBruhatVectorSpace`.

## Formalization Notes
1. `\label{thm: relative position orbits}` and its vector-space corollary (lines 2027–2078,
   `arXiv:2112.00327v1`) need `[OrderTop I]` and `[Nontrivial R]` (`|I_s| ≥ 2`): see
   `isEmpty_crpFree_nat` and `isEmpty_crpFree_of_subsingleton_ring`.
2. `\label{thm: the bruhat decomposition}` and `\label{thm: the general linear bruhat
   decomposition}` (lines 2090–2121, `arXiv:2112.00327v1`) need `[Nontrivial R]` (`|I_s| ≥ 2`),
   and line 2117 writes "vector space" for "free `R`-module".
-/
@[expose] public section
namespace Papers.arxiv_2112_00327
section LinearEquivOrderIso
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
/-- Mapping submodules by `g : M ≃ₗ[R] M` is an order isomorphism of `Submodule R M`. -/
def submoduleMapOrderIso (g : M ≃ₗ[R] M) : Submodule R M ≃o Submodule R M where
  toFun N := N.map (g : M →ₗ[R] M)
  invFun N := N.map (g.symm : M →ₗ[R] M)
  left_inv N := by dsimp; rw [← Submodule.map_comp]; simp
  right_inv N := by dsimp; rw [← Submodule.map_comp]; simp
  map_rel_iff' := fun {N₁ N₂} ↦ ⟨fun h ↦ by
    simpa [← Submodule.map_comp] using Submodule.map_mono (f := (g.symm : M →ₗ[R] M)) h,
    fun h ↦ Submodule.map_mono h⟩
@[simp] theorem submoduleMapOrderIso_apply (g : M ≃ₗ[R] M) (N : Submodule R M) :
    submoduleMapOrderIso g N = N.map (g : M →ₗ[R] M) := rfl
theorem map_linearEquiv_isCompl {N₁ N₂ : Submodule R M} (h : IsCompl N₁ N₂) (g : M ≃ₗ[R] M) :
    IsCompl (N₁.map (g : M →ₗ[R] M)) (N₂.map (g : M →ₗ[R] M)) :=
  ⟨disjoint_iff.mpr <| by rw [← submoduleMapOrderIso_apply, ← submoduleMapOrderIso_apply,
      ← (submoduleMapOrderIso g).map_inf, h.inf_eq_bot, (submoduleMapOrderIso g).map_bot],
   codisjoint_iff.mpr <| by rw [← submoduleMapOrderIso_apply, ← submoduleMapOrderIso_apply,
      ← (submoduleMapOrderIso g).map_sup, h.sup_eq_top, (submoduleMapOrderIso g).map_top]⟩
end LinearEquivOrderIso
namespace Submodule.PosetFiltration
section Action
variable {R M P Q : Type*} [Ring R] [AddCommGroup M] [Module R M] [PartialOrder P] [PartialOrder Q]
/-- Action of `g : M ≃ₗ[R] M` on a poset filtration by mapping each submodule. -/
def smulLinearEquiv (g : M ≃ₗ[R] M) (F : PosetFiltration R M P) : PosetFiltration R M P where
  toFun p := (F p).map (g : M →ₗ[R] M)
  exists_bot := let ⟨p, hp⟩ := F.exists_bot
    ⟨p, by rw [toFun_eq_coe] at hp; rw [hp, Submodule.map_bot]⟩
  exists_top := let ⟨q, hq⟩ := F.exists_top; ⟨q, by
    rw [toFun_eq_coe] at hq
    rw [hq, ← submoduleMapOrderIso_apply, (submoduleMapOrderIso g).map_top]⟩
  mono' _ _ hpq := Submodule.map_mono (F.mono hpq)
lemma smulLinearEquiv_apply (g : M ≃ₗ[R] M) (F : PosetFiltration R M P) (p : P) :
    smulLinearEquiv g F p = (F p).map (g : M →ₗ[R] M) := congrFun (coe_mk _ _ _ _) p
/-- Left action of `GL(M) = (M ≃ₗ[R] M)` on poset filtrations via `(g • F)_p = g(F_p)`. -/
instance instMulActionLinearEquiv : MulAction (M ≃ₗ[R] M) (PosetFiltration R M P) where
  smul := smulLinearEquiv
  one_smul F := ext fun p ↦ (smulLinearEquiv_apply 1 F p).trans (Submodule.map_id (F p))
  mul_smul g₁ g₂ F := ext fun p ↦ by
    change smulLinearEquiv (g₁ * g₂) F p = smulLinearEquiv g₁ (smulLinearEquiv g₂ F) p
    simp only [smulLinearEquiv_apply]; exact Submodule.map_comp _ _ (F p)
@[simp] theorem smul_apply (g : M ≃ₗ[R] M) (F : PosetFiltration R M P) (p : P) :
    (g • F) p = (F p).map (g : M →ₗ[R] M) := smulLinearEquiv_apply g F p
theorem smul_ltSup (g : M ≃ₗ[R] M) (F : PosetFiltration R M P) (p : P) :
    (g • F).ltSup p = (F.ltSup p).map (g : M →ₗ[R] M) := by
  rw [ltSup_def, ltSup_def, ← submoduleMapOrderIso_apply, map_iSup₂]; simp
theorem smul_inter (g : M ≃ₗ[R] M) (E : PosetFiltration R M P) (F : PosetFiltration R M Q) :
    g • (E.inter F) = (g • E).inter (g • F) :=
  ext fun pq ↦ by simpa only [smul_apply, inter_apply, submoduleMapOrderIso_apply] using
    (submoduleMapOrderIso g).map_inf (E pq.1) (F pq.2)
/-- If `C` is a gradation of `F`, then `p ↦ (C p).map g` is a gradation of `g • F`. -/
theorem IsGradation.smul {F : PosetFiltration R M P} {C : P → Submodule R M}
    (hC : F.IsGradation C) (g : M ≃ₗ[R] M) :
    (g • F).IsGradation (fun p ↦ (C p).map (g : M →ₗ[R] M)) := by
  rw [isGradation_def]; intro p; obtain ⟨hsp, hind⟩ := (F.isGradation_def C).mp hC p
  refine ⟨?_, by simpa only [Function.comp_def, submoduleMapOrderIso_apply] using
    hind.map_orderIso (submoduleMapOrderIso g)⟩
  rw [smul_apply, ← hsp, ← submoduleMapOrderIso_apply, map_iSup₂]; simp
/-- If `C₂` grades `F₂`, `C₁` grades `F₁`, and `∀ p, (C₂ p).map g = C₁ p`, then `g • F₂ = F₁`. -/
theorem IsGradation.smul_eq_of_map_eq {F₁ F₂ : PosetFiltration R M P} {C₁ C₂ : P → Submodule R M}
    (h₁ : F₁.IsGradation C₁) (h₂ : F₂.IsGradation C₂) {g : M ≃ₗ[R] M}
    (hmap : ∀ p : P, (C₂ p).map (g : M →ₗ[R] M) = C₁ p) : g • F₂ = F₁ :=
  ext fun p ↦ by
    rw [← (((g • F₂).isGradation_def _).mp (h₂.smul g) p).1, ← ((F₁.isGradation_def C₁).mp h₁ p).1]
    simp only [hmap]
end Action
end Submodule.PosetFiltration
namespace Module.IFlag
section Action
variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I] [WellFoundedLT I]
/-- Linear equivalence between the `i`-th step quotient of `F` and that of `g • F`. -/
noncomputable def stepQuotEquivSmul (g : M ≃ₗ[R] M) (F : IFlag R M I) (i : I) :
    (↥(F i) ⧸ (F.toPosetFiltration.ltSup i).comap (F i).subtype) ≃ₗ[R]
      (↥((g • F.toPosetFiltration) i) ⧸
        ((g • F.toPosetFiltration).ltSup i).comap ((g • F.toPosetFiltration) i).subtype) :=
  (F.isGradation_canonicalGradation.isAlmostGradation.quotientEquiv i).symm ≪≫ₗ
    g.submoduleMap _ ≪≫ₗ (F.isGradation_canonicalGradation.smul g).isAlmostGradation.quotientEquiv i
/-- Linear equivalence between covering-step quotients `F_j / F_i` of `F` and `g • F`. -/
noncomputable def stepCovByEquivSmul (g : M ≃ₗ[R] M) (F : IFlag R M I) {i j : I} (hij : i ⋖ j) :
    (↥(F j) ⧸ (F i).comap (F j).subtype) ≃ₗ[R]
      (↥((g • F.toPosetFiltration) j) ⧸
        ((g • F.toPosetFiltration) i).comap ((g • F.toPosetFiltration) j).subtype) :=
  Submodule.quotEquivOfEq _ _ (congrArg (fun N ↦ N.comap (F j).subtype)
    (F.toPosetFiltration.ltSup_eq_of_covBy hij).symm) ≪≫ₗ stepQuotEquivSmul g F j ≪≫ₗ
  Submodule.quotEquivOfEq _ _ (congrArg (fun N ↦ N.comap ((g • F.toPosetFiltration) j).subtype)
    ((g • F.toPosetFiltration).ltSup_eq_of_covBy hij))
/-- Left action of `GL(M) = (M ≃ₗ[R] M)` on well-ordered `I`-flags. -/
instance instMulActionLinearEquiv : MulAction (M ≃ₗ[R] M) (IFlag R M I) where
  smul g F :=
    { toPosetFiltration := g • F.toPosetFiltration
      isSummand := fun i ↦ let ⟨N', hN'⟩ := F.isSummand i
        ⟨N'.map (g : M →ₗ[R] M),
          (Submodule.PosetFiltration.smul_apply g _ i).symm ▸ map_linearEquiv_isCompl hN' g⟩
      step_finite := fun hij ↦ by
        have _hf := F.step_finite hij; exact Module.Finite.equiv (stepCovByEquivSmul g F hij)
      step_projective := fun hij ↦ by
        have _hp := F.step_projective hij
        exact Module.Projective.of_equiv (stepCovByEquivSmul g F hij)
      step_rankAtStalk := fun hij p ↦
        (congrFun (Module.rankAtStalk_eq_of_equiv (stepCovByEquivSmul g F hij)) p).symm.trans
          (F.step_rankAtStalk hij p)
      ltSup_eq_of_isUpperLimit := fun hi ↦ by
        rw [Submodule.PosetFiltration.smul_ltSup, F.ltSup_eq_of_isUpperLimit hi,
          Submodule.PosetFiltration.smul_apply] }
  one_smul F := toPosetFiltration_injective (one_smul _ F.toPosetFiltration)
  mul_smul g₁ g₂ F := toPosetFiltration_injective (mul_smul g₁ g₂ F.toPosetFiltration)
@[simp] theorem toPosetFiltration_smul (g : M ≃ₗ[R] M) (F : IFlag R M I) :
    (g • F).toPosetFiltration = g • F.toPosetFiltration := rfl
@[simp] theorem smul_apply (g : M ≃ₗ[R] M) (F : IFlag R M I) (i : I) :
    (g • F) i = (F i).map (g : M →ₗ[R] M) := by
  rw [← coe_toPosetFiltration, toPosetFiltration_smul, Submodule.PosetFiltration.smul_apply]; rfl
theorem IsSuccessivelyFree.smul {F : IFlag R M I} (hF : F.IsSuccessivelyFree) (g : M ≃ₗ[R] M) :
    (g • F).IsSuccessivelyFree := fun i ↦ by
  have h := Module.Free.of_equiv' ((isSuccessivelyFree_def F).mp hF i) (stepQuotEquivSmul g F i)
  rwa [← toPosetFiltration_smul, coe_toPosetFiltration] at h
@[simp] theorem isSuccessivelyFree_smul_iff (g : M ≃ₗ[R] M) (F : IFlag R M I) :
    (g • F).IsSuccessivelyFree ↔ F.IsSuccessivelyFree :=
  ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩
end Action
end Module.IFlag
section RelativePositionAction
variable {R M I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I] [WellFoundedLT I] [LinearOrder J] [WellFoundedLT J]
theorem InConstantRelativePosition.smul {E : Module.IFlag R M I} {F : Module.IFlag R M J}
    (h : InConstantRelativePosition E F) (g : M ≃ₗ[R] M) :
    InConstantRelativePosition (g • E) (g • F) := by
  obtain ⟨C, hC, h1, h2⟩ := h
  have heq := fun p ↦ (Module.isRankOneProjective_iff_of_equiv (g.submoduleMap (C p))).symm
  refine ⟨fun pq ↦ (C pq).map (g : M →ₗ[R] M), ?_, fun i ↦ by simpa only [heq] using h1 i,
    fun j ↦ by simpa only [heq] using h2 j⟩
  rw [Module.IFlag.toPosetFiltration_smul, Module.IFlag.toPosetFiltration_smul,
    ← Submodule.PosetFiltration.smul_inter]; exact hC.smul g
theorem InConstantFreeRelativePosition.smul {E : Module.IFlag R M I} {F : Module.IFlag R M J}
    (h : InConstantFreeRelativePosition E F) (g : M ≃ₗ[R] M) :
    InConstantFreeRelativePosition (g • E) (g • F) := by
  obtain ⟨C, hC, h1, h2⟩ := h
  have heq := fun p ↦ (Module.isRankOneFree_iff_of_equiv (g.submoduleMap (C p))).symm
  refine ⟨fun pq ↦ (C pq).map (g : M →ₗ[R] M), ?_, fun i ↦ by simpa only [heq] using h1 i,
    fun j ↦ by simpa only [heq] using h2 j⟩
  rw [Module.IFlag.toPosetFiltration_smul, Module.IFlag.toPosetFiltration_smul,
    ← Submodule.PosetFiltration.smul_inter]; exact hC.smul g
/-- The relative-position bijection `w_{E, F}` is invariant under simultaneous `GL(M)` action. -/
@[simp] theorem relPosEquiv_smul {E : Module.IFlag R M I} {F : Module.IFlag R M J}
    (h : InConstantRelativePosition E F) (g : M ≃ₗ[R] M) :
    relPosEquiv (h.smul g) = relPosEquiv h := by
  refine Equiv.ext fun i ↦ ?_; symm; have hC := h.choose_spec.1
  have hgC : (((g • E).toPosetFiltration).inter ((g • F).toPosetFiltration)).IsGradation
      (fun pq ↦ (h.choose pq).map (g : M →ₗ[R] M)) := by
    rw [Module.IFlag.toPosetFiltration_smul, Module.IFlag.toPosetFiltration_smul,
      ← Submodule.PosetFiltration.smul_inter]; exact hC.smul g
  exact (isRankOneProjective_iff_eq_relPosEquiv (h.smul g) hgC i (relPosEquiv h i)).mp <|
    (isRankOneProjective_of_relPosEquiv h hC i).of_equiv
      (g.submoduleMap (h.choose (i.1, (relPosEquiv h i).1)))
theorem relPosEquiv_congr_right {E : Module.IFlag R M I} {F₁ F₂ : Module.IFlag R M J}
    (hF : F₁ = F₂) (h₁ : InConstantRelativePosition E F₁) (h₂ : InConstantRelativePosition E F₂) :
    relPosEquiv h₁ = relPosEquiv h₂ := by subst hF; rfl
/-- Left `GL(M)` action on `CRP_I(M)`. -/
scoped instance instMulActionLinearEquivCRP : MulAction (M ≃ₗ[R] M) (CRP R M I) where
  smul g p := ⟨(g • p.1.1, g • p.1.2), p.2.smul g⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul _ p.1.1) (one_smul _ p.1.2))
  mul_smul g₁ g₂ p := Subtype.ext (Prod.ext (mul_smul g₁ g₂ p.1.1) (mul_smul g₁ g₂ p.1.2))
/-- Left `GL(M)` action on `CRP_I^free(M)`. -/
scoped instance instMulActionLinearEquivCRPFree : MulAction (M ≃ₗ[R] M) (CRPFree R M I) where
  smul g p := ⟨(g • p.1.1, g • p.1.2), p.2.smul g⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul _ p.1.1) (one_smul _ p.1.2))
  mul_smul g₁ g₂ p := Subtype.ext (Prod.ext (mul_smul g₁ g₂ p.1.1) (mul_smul g₁ g₂ p.1.2))
@[simp] theorem coe_smul_crp (g : M ≃ₗ[R] M) (p : CRP R M I) :
    ((g • p : CRP R M I) : Module.IFlag R M I × Module.IFlag R M I) = (g • p.1.1, g • p.1.2) := rfl
@[simp] theorem coe_smul_crpFree (g : M ≃ₗ[R] M) (p : CRPFree R M I) :
    ((g • p : CRPFree R M I) : Module.IFlag R M I × Module.IFlag R M I) =
      (g • p.1.1, g • p.1.2) := rfl
end RelativePositionAction
section BasisFlagsAndTransitivity
variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
/-- Linear equivalence `R ≃ₗ[R] R ∙ b j` sending `1` to the basis vector `b j`. -/
noncomputable def basisSingleEquiv (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M)
    (j : Order.SuccessorSubtype I) : R ≃ₗ[R] ↥(R ∙ b j) :=
  LinearEquiv.ofBijective ((LinearMap.toSpanSingleton R M (b j)).codRestrict (R ∙ b j)
    fun r ↦ Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
    ⟨fun _ _ h ↦ by simpa [b.repr_self] using congrArg (fun x ↦ b.repr x j) (Subtype.ext_iff.mp h),
     fun ⟨_, hx⟩ ↦ let ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx; ⟨r, Subtype.ext hr⟩⟩
lemma repr_eq_zero_of_mem_span_single {κ : Type*} (b : _root_.Module.Basis κ R M) {j k : κ}
    {x : M} (hx : x ∈ R ∙ b j) (hjk : j ≠ k) : b.repr x k = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx; simp [b.repr_self, hjk]
lemma iSupIndep_of_repr_eq_zero {κ α : Type*} (b : _root_.Module.Basis κ R M)
    {C : α → Submodule R M} (ι : κ → α)
    (hsupp : ∀ a x, x ∈ C a → ∀ k, ι k ≠ a → b.repr x k = 0) : _root_.iSupIndep C := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s v hv hsum a₀ ha₀
  refine b.repr.injective <| Finsupp.ext fun k ↦ ?_
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hk : ι k = a₀
  · have h0 : (∑ a ∈ s, b.repr (v a)) k = 0 := by rw [← map_sum, hsum, map_zero]; rfl
    have hsum_k : (∑ a ∈ s, b.repr (v a)) k = ∑ a ∈ s, b.repr (v a) k := by simp
    rwa [hsum_k, Finset.sum_eq_single a₀
      (fun a ha hne ↦ hsupp a (v a) (hv a ha) k (hk.trans_ne hne.symm))
      (fun habs ↦ (habs ha₀).elim)] at h0
  · exact hsupp a₀ (v a₀) (hv a₀ ha₀) k hk
/-- Canonical gradation of a basis flag, equal to `R ∙ b ⟨i, hi⟩` on `I_s` and `⊥` elsewhere. -/
noncomputable def basisGradation (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M) (i : I) :
    Submodule R M := by classical exact if hi : Order.IsSuccessorElem i then R ∙ b ⟨i, hi⟩ else ⊥
lemma iSupIndep_basisGradation (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M) :
    _root_.iSupIndep (basisGradation b) :=
  iSupIndep_of_repr_eq_zero b Subtype.val fun a x hx k hka ↦ by
    dsimp only [basisGradation] at hx; split_ifs at hx with ha
    · exact repr_eq_zero_of_mem_span_single b hx fun h ↦ hka (congrArg Subtype.val h).symm
    · rw [(Submodule.mem_bot R).mp hx]; simp
lemma biSup_basisGradation_eq_span (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M)
    (i : I) : (⨆ k ≤ i, basisGradation b k) =
      Submodule.span R (b '' { j : Order.SuccessorSubtype I | j.1 ≤ i }) := by
  classical
  refine le_antisymm (iSup₂_le fun k hki ↦ ?_) (Submodule.span_le.mpr ?_)
  · dsimp only [basisGradation]; split_ifs with hk
    exacts [Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨⟨k, hk⟩, hki, rfl⟩), bot_le]
  · rintro _ ⟨j, hji, rfl⟩; have hji' : j.1 ≤ i := hji
    exact (le_iSup₂_of_le (f := fun k (_ : k ≤ i) ↦ basisGradation b k) j.1 hji' le_rfl)
      (by simp [basisGradation, j.2])
variable [WellFoundedLT I]
/-- Poset filtration attached to `b : Basis I_s R M`, with piece `Span_R { b j | j ≤ i }`. -/
noncomputable def basisPosetFiltration [OrderTop I]
    (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M) : Submodule.PosetFiltration R M I where
  toFun i := Submodule.span R (b '' { j : Order.SuccessorSubtype I | j.1 ≤ i })
  exists_bot := by
    let i₀ : I := (wellFounded_lt (α := I)).min Set.univ ⟨⊤, Set.mem_univ ⊤⟩
    have hmin : IsMin i₀ := fun k _ ↦
      le_of_not_gt fun hlt ↦ (wellFounded_lt (α := I)).not_lt_min Set.univ (Set.mem_univ k) hlt
    have hemp : { j : Order.SuccessorSubtype I | j.1 ≤ i₀ } = ∅ := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj ↦ Order.not_isSuccessorElem_of_isMin (le_antisymm hj (hmin hj) ▸ hmin) j.2
    exact ⟨i₀, by simp [hemp]⟩
  exists_top := ⟨⊤, by
    have huniv : { j : Order.SuccessorSubtype I | j.1 ≤ (⊤ : I) } = Set.univ := by ext; simp
    rw [huniv, Set.image_univ]; exact b.span_eq⟩
  mono' _ _ hij := Submodule.span_mono (Set.image_mono fun _ hk ↦ le_trans hk hij)
@[simp] lemma basisPosetFiltration_apply [OrderTop I]
    (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M) (i : I) :
    basisPosetFiltration b i = Submodule.span R (b '' { j : Order.SuccessorSubtype I | j.1 ≤ i }) :=
  congrFun (Submodule.PosetFiltration.coe_mk _ _ _ _) i
lemma isGradation_basisGradation [OrderTop I]
    (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M) :
    (basisPosetFiltration b).IsGradation (basisGradation b) :=
  Submodule.PosetFiltration.isGradation_of_spans_of_iSupIndep
    (fun i ↦ (biSup_basisGradation_eq_span b i).trans (basisPosetFiltration_apply b i).symm)
    (iSupIndep_basisGradation b)
/-- Covering-step quotient equivalence `R ≃ₗ[R] F_j / F_i` for `basisPosetFiltration b`. -/
noncomputable def basisStepEquiv [OrderTop I]
    (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M) {i j : I} (hij : i ⋖ j) :
    R ≃ₗ[R] ↥(basisPosetFiltration b j) ⧸
      (basisPosetFiltration b i).comap (basisPosetFiltration b j).subtype := by
  have hj : Order.IsSuccessorElem j := Order.IsSuccessorElem.of_covBy hij
  have hbg : basisGradation b j = R ∙ b ⟨j, hj⟩ := by simp [basisGradation, hj]
  exact basisSingleEquiv b ⟨j, hj⟩ ≪≫ₗ LinearEquiv.ofEq _ _ hbg.symm ≪≫ₗ
    (isGradation_basisGradation b).isAlmostGradation.quotientEquiv j ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (congrArg (fun N ↦ N.comap (basisPosetFiltration b j).subtype)
      ((basisPosetFiltration b).ltSup_eq_of_covBy hij))
/-- The well-ordered `I`-flag attached to `b`, with `i`-th piece `Span_R { b j | j ≤ i }`. -/
noncomputable def Module.Basis.toIFlag [OrderTop I]
    (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M) : Module.IFlag R M I := by
  have _hfree : Module.Free R M := Module.Free.of_basis b
  refine Module.IFlag.mkOfProjective (basisPosetFiltration b) (fun i ↦ ?_)
    (fun _ _ hij ↦ Module.Finite.equiv (basisStepEquiv b hij))
    (fun _ _ hij p ↦
      ((Module.isRankOneFree_self R).of_equiv (basisStepEquiv b hij)).rankAtStalk_eq_one p)
    (fun i hi ↦ ?_)
  · classical
    have hFi : basisPosetFiltration b i = ⨆ k ∈ ({ k : I | k ≤ i } : Set I), basisGradation b k :=
      (basisPosetFiltration_apply b i).trans (biSup_basisGradation_eq_span b i).symm
    refine ⟨⨆ k ∈ ({ k : I | ¬ k ≤ i } : Set I), basisGradation b k,
      hFi ▸ (iSupIndep_basisGradation b).disjoint_biSup_biSup
        (Set.disjoint_left.mpr fun _ hA hB ↦ hB hA), codisjoint_iff_le_sup.mpr ?_⟩
    rw [← b.span_eq, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    have hbj : b j ∈ basisGradation b j.1 := by simp [basisGradation, j.2]
    by_cases hji : j.1 ≤ i
    · exact Submodule.mem_sup_left <| hFi ▸
        (le_iSup₂_of_le (f := fun k (_ : k ∈ ({ k : I | k ≤ i } : Set I)) ↦
          basisGradation b k) j.1 hji le_rfl) hbj
    · exact Submodule.mem_sup_right ((le_iSup₂_of_le (f := fun k (_ : k ∈ ({ k : I | ¬ k ≤ i } :
        Set I)) ↦ basisGradation b k) j.1 hji le_rfl) hbj)
  · have hag := ((basisPosetFiltration b).isAlmostGradation_def _).mp
      (isGradation_basisGradation b).isAlmostGradation i
    have hbot : basisGradation b i = ⊥ := by simp [basisGradation, Order.isUpperLimitElem_def.mp hi]
    simpa [hbot] using hag.1
@[simp] theorem toIFlag_toPosetFiltration [OrderTop I]
    (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M) :
    (Module.Basis.toIFlag b).toPosetFiltration = basisPosetFiltration b := rfl
@[simp] theorem toIFlag_apply [OrderTop I] (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M)
    (i : I) : Module.Basis.toIFlag b i =
      Submodule.span R (b '' { j : Order.SuccessorSubtype I | j.1 ≤ i }) := by
  rw [← Module.IFlag.coe_toPosetFiltration, toIFlag_toPosetFiltration, basisPosetFiltration_apply]
/-- Every basis flag `Module.Basis.toIFlag b` is successively free. -/
theorem isSuccessivelyFree_toIFlag [OrderTop I]
    (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M) :
    (Module.Basis.toIFlag b).IsSuccessivelyFree := by
  have hGrad : (Module.Basis.toIFlag b).toPosetFiltration.IsGradation (basisGradation b) :=
    isGradation_basisGradation b
  rw [Module.IFlag.isSuccessivelyFree_iff_of_isGradation hGrad]; intro j
  have hbg : basisGradation b j.1 = R ∙ b j := by simp [basisGradation, j.2]
  exact Module.Free.of_equiv' (inferInstance : Module.Free R R)
    (basisSingleEquiv b j ≪≫ₗ LinearEquiv.ofEq _ _ hbg.symm)
/-- Chosen coordinate equivalence `D_j ≃ₗ[R] R` on a free rank-one successor piece `D_j`. -/
noncomputable def adaptedGradationEquiv [Nontrivial R] {E : Module.IFlag R M I} {D}
    (hD : E.toPosetFiltration.IsGradation D)
    (hfree : ∀ j : Order.SuccessorSubtype I, Module.Free R ↥(D j.1))
    (j : Order.SuccessorSubtype I) : ↥(D j.1) ≃ₗ[R] R :=
  (Module.isRankOneFree_iff_nonempty_linearEquiv_self.mp <|
    (Module.IFlag.isRankOneProjective_gradation_of_isSuccessorElem hD j.2).isRankOneFree_iff_free
      |>.mpr (hfree j)).some
lemma span_adaptedGradationEquiv_symm_one [Nontrivial R] {E : Module.IFlag R M I} {D}
    (hD : E.toPosetFiltration.IsGradation D)
    (hfree : ∀ j : Order.SuccessorSubtype I, Module.Free R ↥(D j.1))
    (j : Order.SuccessorSubtype I) :
    R ∙ ((adaptedGradationEquiv hD hfree j).symm 1 : M) = D j.1 := by
  set e := adaptedGradationEquiv hD hfree j
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr (e.symm 1).2) fun x hx ↦
    Submodule.mem_span_singleton.mpr ⟨e ⟨x, hx⟩, ?_⟩
  have h1 : e.symm (e ⟨x, hx⟩ • (1 : R)) = ⟨x, hx⟩ := by
    rw [smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  exact congrArg Subtype.val ((map_smul e.symm _ _).symm.trans h1)
/-- Adapted basis for a gradation `D` of `E` with free successor pieces over `[Nontrivial R]`. -/
noncomputable def adaptedBasisOfGradation [Nontrivial R] {E : Module.IFlag R M I} {D}
    (hD : E.toPosetFiltration.IsGradation D)
    (hfree : ∀ j : Order.SuccessorSubtype I, Module.Free R ↥(D j.1)) :
    _root_.Module.Basis (Order.SuccessorSubtype I) R M := by
  let e := adaptedGradationEquiv hD hfree
  let v : Order.SuccessorSubtype I → M := fun j ↦ ((e j).symm 1 : ↥(D j.1))
  have _hdir : IsDirectedOrder I := ⟨fun a b ↦ ⟨max a b, le_max_left a b, le_max_right a b⟩⟩
  have hInd : _root_.iSupIndep (fun j : Order.SuccessorSubtype I ↦ D j.1) :=
    hD.iSupIndep_of_isDirected.comp Subtype.val_injective
  have hli : LinearIndependent R v := by
    rw [LinearIndependent, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro l hl
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
    have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hInd l.support
      (fun j ↦ l j • v j) (fun j _ ↦ Submodule.smul_mem (D j.1) (l j) ((e j).symm 1).2) hl
    ext j; by_cases hj : j ∈ l.support
    · have hj0 : (e j).symm (l j • (1 : R)) = 0 := Subtype.ext <|
        (congrArg Subtype.val (map_smul (e j).symm _ _)).trans (hzero j hj)
      simpa using congrArg (e j) hj0
    · exact Finsupp.notMem_support_iff.mp hj
  refine _root_.Module.Basis.mk hli ?_
  obtain ⟨i_top, _, hi_top⟩ := E.exists_greatest_eq_top; rw [← hi_top]
  change E.toPosetFiltration i_top ≤ Submodule.span R (Set.range v)
  rw [← ((E.toPosetFiltration.isGradation_def D).mp hD i_top).1]; refine iSup₂_le fun k _ ↦ ?_
  by_cases hk : Order.IsSuccessorElem k
  · exact (span_adaptedGradationEquiv_symm_one hD hfree ⟨k, hk⟩) ▸
      Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨⟨k, hk⟩, rfl⟩)
  · rw [Module.IFlag.gradation_eq_bot_of_not_isSuccessorElem hD hk]; exact bot_le
lemma adaptedBasisOfGradation_span [Nontrivial R] {E : Module.IFlag R M I} {D}
    (hD : E.toPosetFiltration.IsGradation D)
    (hfree : ∀ j : Order.SuccessorSubtype I, Module.Free R ↥(D j.1))
    (j : Order.SuccessorSubtype I) : R ∙ adaptedBasisOfGradation hD hfree j = D j.1 := by
  dsimp only [adaptedBasisOfGradation]; rw [_root_.Module.Basis.mk_apply]
  exact span_adaptedGradationEquiv_symm_one hD hfree j
/-- Any successively free `I`-flag over `[Nontrivial R]` produces an `I_s`-basis of `M`. -/
theorem nonempty_basis_of_isSuccessivelyFree [Nontrivial R] {E : Module.IFlag R M I}
    (hE : E.IsSuccessivelyFree) : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) R M) :=
  ⟨adaptedBasisOfGradation E.isGradation_canonicalGradation
    ((Module.IFlag.isSuccessivelyFree_iff_of_isGradation E.isGradation_canonicalGradation).mp hE)⟩
/-- Pairwise transitivity of `GL(M)` on successively free `I`-flags over a nontrivial ring. -/
theorem exists_linearEquiv_smul_eq [Nontrivial R] {E F : Module.IFlag R M I}
    (hE : E.IsSuccessivelyFree) (hF : F.IsSuccessivelyFree) : ∃ g : M ≃ₗ[R] M, g • E = F := by
  have hDE := E.isGradation_canonicalGradation; have hDF := F.isGradation_canonicalGradation
  have hfE := (Module.IFlag.isSuccessivelyFree_iff_of_isGradation hDE).mp hE
  have hfF := (Module.IFlag.isSuccessivelyFree_iff_of_isGradation hDF).mp hF
  let bE := adaptedBasisOfGradation hDE hfE; let bF := adaptedBasisOfGradation hDF hfF
  let g : M ≃ₗ[R] M := bE.equiv bF (Equiv.refl _)
  refine ⟨g, Module.IFlag.toPosetFiltration_injective <| hDF.smul_eq_of_map_eq hDE fun k ↦ ?_⟩
  by_cases hk : Order.IsSuccessorElem k
  · have hgb : (g : M →ₗ[R] M) (bE ⟨k, hk⟩) = bF ⟨k, hk⟩ := by
      simp [g, _root_.Module.Basis.equiv_apply]
    rw [← adaptedBasisOfGradation_span hDE hfE ⟨k, hk⟩, Submodule.map_span, Set.image_singleton,
      hgb, adaptedBasisOfGradation_span hDF hfF ⟨k, hk⟩]
  · rw [Module.IFlag.gradation_eq_bot_of_not_isSuccessorElem hDE hk, Submodule.map_bot,
      Module.IFlag.gradation_eq_bot_of_not_isSuccessorElem hDF hk]
/-- Transitivity of `GL(M)` from a basis flag. -/
theorem exists_linearEquiv_smul_eq_of_isSuccessivelyFree [Nontrivial R] [OrderTop I]
    (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M) {F : Module.IFlag R M I}
    (hF : F.IsSuccessivelyFree) : ∃ g : M ≃ₗ[R] M, g • Module.Basis.toIFlag b = F :=
  exists_linearEquiv_smul_eq (isSuccessivelyFree_toIFlag b) hF
end BasisFlagsAndTransitivity
section ErrataCounterexamples
private def natEquivSuccessorSubtype : ℕ ≃ Order.SuccessorSubtype ℕ where
  toFun n := ⟨n + 1, Order.IsSuccessorElem.of_covBy ⟨Nat.lt_succ_self n, fun _ _ _ ↦ by omega⟩⟩
  invFun j := j.1 - 1
  left_inv _ := rfl
  right_inv := fun
    | ⟨0, hk⟩ => (Order.not_isSuccessorElem_of_isMin (fun _ _ ↦ Nat.zero_le _) hk).elim
    | ⟨_ + 1, _⟩ => rfl
/-- Counterexample showing `[OrderTop I]` cannot be omitted in `\label{thm: relative position
orbits}`: `ℕ →₀ R` has a `ℕ_s`-basis yet `CRPFree R (ℕ →₀ R) ℕ` is empty over `[Nontrivial R]`. -/
theorem isEmpty_crpFree_nat (R : Type*) [CommRing R] [Nontrivial R] :
    Nonempty (_root_.Module.Basis (Order.SuccessorSubtype ℕ) R (ℕ →₀ R)) ∧
      IsEmpty (CRPFree R (ℕ →₀ R) ℕ) ∧
      IsEmpty (Quotient (MulAction.orbitRel ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (CRPFree R (ℕ →₀ R) ℕ)) ≃
        Equiv.Perm (Order.SuccessorSubtype ℕ)) := by
  refine ⟨⟨Finsupp.basisSingleOne.reindex natEquivSuccessorSubtype⟩,
    ⟨fun p ↦ (Module.IFlag.isEmpty_nat (R := R) (M := ℕ →₀ R)).false p.1.1⟩,
    ⟨fun e ↦ let ⟨p, _⟩ := Quotient.exists_rep (e.symm 1)
      (Module.IFlag.isEmpty_nat (R := R) (M := ℕ →₀ R)).false p.1.1⟩⟩
/-- Counterexample showing `[Nontrivial R]` is needed in `\label{thm: relative position orbits}`:
over `[Subsingleton R]`, `CRPFree R ((Fin 3)_s →₀ R) (Fin 3)` is empty while `|Perm| = 2`. -/
theorem isEmpty_crpFree_of_subsingleton_ring (R : Type*) [CommRing R] [Subsingleton R] :
    IsEmpty (CRPFree R (Order.SuccessorSubtype (Fin 3) →₀ R) (Fin 3)) ∧
      IsEmpty (Quotient (MulAction.orbitRel
          ((Order.SuccessorSubtype (Fin 3) →₀ R) ≃ₗ[R] (Order.SuccessorSubtype (Fin 3) →₀ R))
          (CRPFree R (Order.SuccessorSubtype (Fin 3) →₀ R) (Fin 3))) ≃
        Equiv.Perm (Order.SuccessorSubtype (Fin 3))) := by
  have hj₁ : Order.IsSuccessorElem (1 : Fin 3) := Order.IsSuccessorElem.of_covBy (p := (0 : Fin 3))
    ⟨by decide, fun m h1 h2 ↦ by rcases m with ⟨m, _⟩; simp [Fin.lt_def] at h1 h2; omega⟩
  have hj₂ : Order.IsSuccessorElem (2 : Fin 3) := Order.IsSuccessorElem.of_covBy (p := (1 : Fin 3))
    ⟨by decide, fun m h1 h2 ↦ by rcases m with ⟨m, _⟩; simp [Fin.lt_def] at h1 h2; omega⟩
  have hEmpty : IsEmpty (CRPFree R (Order.SuccessorSubtype (Fin 3) →₀ R) (Fin 3)) := ⟨fun p ↦ by
    obtain ⟨C, _, h1, _⟩ := p.2; obtain ⟨_, _, huniq⟩ := h1 ⟨1, hj₁⟩
    have hr1 (j : Order.SuccessorSubtype (Fin 3)) : Module.IsRankOneFree R ↥(C (1, j.1)) := by
      have _hsub : Subsingleton ↥(C (1, j.1)) := Module.subsingleton R _
      exact ⟨Module.Free.of_subsingleton R _, Module.Finite.of_surjective (0 : R →ₗ[R] _)
        fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun q ↦ (IsEmpty.false q).elim⟩
    have hval : (1 : Fin 3) = 2 := congrArg Subtype.val <|
      (huniq ⟨1, hj₁⟩ (hr1 ⟨1, hj₁⟩)).trans (huniq ⟨2, hj₂⟩ (hr1 ⟨2, hj₂⟩)).symm
    exact absurd hval (by decide)⟩
  exact ⟨hEmpty, ⟨fun e ↦ let ⟨p, _⟩ := Quotient.exists_rep (e.symm 1); hEmpty.false p⟩⟩
end ErrataCounterexamples
section RelativePositionOrbits
variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I] [WellFoundedLT I]
/-- Pairwise gradation of `(b.reindex w.symm).toIFlag ∩ b.toIFlag` supported on `graph(w)`. -/
noncomputable def permPairGradation (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M)
    (w : Equiv.Perm (Order.SuccessorSubtype I)) (pq : I × I) : Submodule R M := by
  classical exact if hi : Order.IsSuccessorElem pq.1 then
    if pq.2 = (w ⟨pq.1, hi⟩).1 then R ∙ b (w ⟨pq.1, hi⟩) else ⊥ else ⊥
lemma exists_crpFree_of_perm [Nontrivial R] [OrderTop I]
    (b : _root_.Module.Basis (Order.SuccessorSubtype I) R M)
    (w : Equiv.Perm (Order.SuccessorSubtype I)) :
    ∃ p : CRPFree R M I, relPosEquiv p.2.inConstantRelativePosition = w := by
  classical
  let E := Module.Basis.toIFlag (b.reindex w.symm); let F := Module.Basis.toIFlag b
  let C := permPairGradation b w
  have hIndC : _root_.iSupIndep C :=
    iSupIndep_of_repr_eq_zero b (fun j ↦ ((w.symm j).1, j.1)) fun pq x hx k hkpq ↦ by
      dsimp only [C, permPairGradation] at hx; split_ifs at hx with hu hwu
      · exact repr_eq_zero_of_mem_span_single b hx fun h ↦ hkpq <| Prod.ext
          (by simpa using congrArg (fun z : Order.SuccessorSubtype I ↦ (w.symm z).1) h.symm)
          (hwu.trans (congrArg Subtype.val h)).symm
      all_goals rw [(Submodule.mem_bot R).mp hx]; simp
  have hGrad : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C := by
    refine Submodule.PosetFiltration.isGradation_inter_of_top_slices (i_top := ⊤) (fun _ ↦ le_top)
      (j_top := ⊤) (fun _ ↦ le_top) (fun i ↦ ⟨?_, hIndC.comp Subtype.val_injective⟩)
      (fun j ↦ ⟨?_, hIndC.comp Subtype.val_injective⟩)
    · rw [toIFlag_toPosetFiltration, ← ((isGradation_basisGradation (b.reindex w.symm) i).1)]
      refine le_antisymm (iSup₂_le fun pq hpq ↦ ?_) (iSup₂_le fun k hki ↦ ?_)
      · dsimp only [C, permPairGradation]; split_ifs with hk
        · exact le_iSup₂_of_le pq.1 hpq.1 (by simp [basisGradation, hk])
        all_goals exact bot_le
      · dsimp only [basisGradation]; split_ifs with hk
        · exact le_iSup₂_of_le (k, (w ⟨k, hk⟩).1) ⟨hki, le_top⟩ (by simp [C, permPairGradation, hk])
        · exact bot_le
    · rw [toIFlag_toPosetFiltration, ← ((isGradation_basisGradation b j).1)]
      refine le_antisymm (iSup₂_le fun pq hpq ↦ ?_) (iSup₂_le fun l hlj ↦ ?_)
      · dsimp only [C, permPairGradation]; split_ifs with hk hwk
        · have hsucc2 : Order.IsSuccessorElem pq.2 := hwk ▸ (w ⟨pq.1, hk⟩).2
          exact le_iSup₂_of_le pq.2 hpq.2
            (by simp [basisGradation, hsucc2, (Subtype.ext hwk : ⟨pq.2, hsucc2⟩ = w ⟨pq.1, hk⟩)])
        all_goals exact bot_le
      · dsimp only [basisGradation]; split_ifs with hl
        · have hw_eq : w ⟨(w.symm ⟨l, hl⟩).1, (w.symm ⟨l, hl⟩).2⟩ = ⟨l, hl⟩ := by simp
          exact le_iSup₂_of_le ((w.symm ⟨l, hl⟩).1, l) ⟨le_top, hlj⟩
            (by simp [C, permPairGradation, (w.symm ⟨l, hl⟩).2, hw_eq])
        · exact bot_le
  have hCi_eq : ∀ i : Order.SuccessorSubtype I, C (i.1, (w i).1) = R ∙ b (w i) :=
    fun i ↦ by simp [C, permPairGradation, i.2]
  have hnot : ∀ (i j : Order.SuccessorSubtype I), j.1 ≠ (w i).1 →
      ¬ Module.IsRankOneFree R ↥(C (i.1, j.1)) := fun i j hne hj ↦ by
    have hbot : C (i.1, j.1) = ⊥ := by simp [C, permPairGradation, i.2, hne]
    have _hsub : Subsingleton ↥(C (i.1, j.1)) := hbot ▸ inferInstance
    exact Module.not_isRankOneFree_of_subsingleton hj
  have hFree : InConstantFreeRelativePosition E F :=
    ⟨C, hGrad, fun i ↦ ⟨w i, (Module.isRankOneFree_self R).of_equiv
        (basisSingleEquiv b (w i) ≪≫ₗ LinearEquiv.ofEq _ _ (hCi_eq i).symm),
      fun j hj ↦ by_contra fun hne ↦ hnot i j (fun h ↦ hne (Subtype.ext h)) hj⟩,
      fun j ↦ ⟨w.symm j, (Module.isRankOneFree_self R).of_equiv
        (basisSingleEquiv b j ≪≫ₗ LinearEquiv.ofEq _ _ (by simpa using (hCi_eq (w.symm j)).symm)),
      fun i hi ↦ by_contra fun hne ↦
        hnot i j (fun h ↦ hne ((Equiv.eq_symm_apply w).mpr (Subtype.ext h).symm)) hi⟩⟩
  refine ⟨⟨(E, F), hFree⟩, Equiv.ext fun i ↦ ?_⟩
  have hproj := ((Module.isRankOneFree_self R).of_equiv
    (basisSingleEquiv b (w i) ≪≫ₗ LinearEquiv.ofEq _ _ (hCi_eq i).symm)).isRankOneProjective
  exact ((isRankOneProjective_iff_eq_relPosEquiv hFree.inConstantRelativePosition hGrad i
    (w i)).mp hproj).symm
lemma projRightGradation_eq_span_adaptedBasis [Nontrivial R] {p : CRPFree R M I} {C}
    (hC : (p.1.1.toPosetFiltration.inter p.1.2.toPosetFiltration).IsGradation C)
    (hL : p.1.1.toPosetFiltration.IsGradation (Submodule.PosetFiltration.projLeftGradation C))
    (hf : ∀ i : Order.SuccessorSubtype I,
      Module.Free R ↥(Submodule.PosetFiltration.projLeftGradation C i.1))
    (j : Order.SuccessorSubtype I) :
    Submodule.PosetFiltration.projRightGradation C j.1 =
      R ∙ adaptedBasisOfGradation hL hf ((relPosEquiv p.2.inConstantRelativePosition).symm j) := by
  let i := (relPosEquiv p.2.inConstantRelativePosition).symm j
  rw [projRightGradation_eq_of_inConstantRelativePosition p.2.inConstantRelativePosition hC j,
    adaptedBasisOfGradation_span hL hf i,
    projLeftGradation_eq_of_inConstantRelativePosition p.2.inConstantRelativePosition hC i]
  dsimp only [i]; rw [Equiv.apply_symm_apply]
/-- Orbit-invariant relative-position map `GL(M) \ CRP_I^free(M) → Perm(I_s)`. -/
noncomputable def crpFreeOrbitToPerm : Quotient (MulAction.orbitRel (M ≃ₗ[R] M) (CRPFree R M I)) →
    Equiv.Perm (Order.SuccessorSubtype I) :=
  Quotient.lift (fun p : CRPFree R M I ↦ relPosEquiv p.2.inConstantRelativePosition)
    fun _ p₂ ⟨g, h⟩ ↦ h ▸ relPosEquiv_smul p₂.2.inConstantRelativePosition g
lemma bijective_crpFreeOrbitToPerm [Nontrivial R] [OrderTop I]
    (hb : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) R M)) :
    Function.Bijective (crpFreeOrbitToPerm (R := R) (M := M) (I := I)) := by
  refine ⟨?_, fun w ↦ ?_⟩
  · refine Quotient.ind₂ fun p₁ p₂ hfw ↦ Quotient.sound ?_
    dsimp only [crpFreeOrbitToPerm, Quotient.lift_mk] at hfw
    obtain ⟨C₁, hC₁, _, _⟩ := p₁.2; obtain ⟨C₂, hC₂, _, _⟩ := p₂.2
    have hL₁ := Module.IFlag.isGradation_projLeftGradation_of_inter hC₁
    have hL₂ := Module.IFlag.isGradation_projLeftGradation_of_inter hC₂
    have hR₁ := Module.IFlag.isGradation_projRightGradation_of_inter hC₁
    have hR₂ := Module.IFlag.isGradation_projRightGradation_of_inter hC₂
    have hf₁ := (Module.IFlag.isSuccessivelyFree_iff_of_isGradation hL₁).mp <|
      p₁.2.inConstantRelativePosition.symm.isSuccessivelyFree_iff_inConstantFreeRelativePosition.mpr
        p₁.2.symm
    have hf₂ := (Module.IFlag.isSuccessivelyFree_iff_of_isGradation hL₂).mp <|
      p₂.2.inConstantRelativePosition.symm.isSuccessivelyFree_iff_inConstantFreeRelativePosition.mpr
        p₂.2.symm
    let b₁ := adaptedBasisOfGradation hL₁ hf₁; let b₂ := adaptedBasisOfGradation hL₂ hf₂
    let g : M ≃ₗ[R] M := b₂.equiv b₁ (Equiv.refl _)
    have hgb (i) : (g : M →ₗ[R] M) (b₂ i) = b₁ i := by simp [g, _root_.Module.Basis.equiv_apply]
    refine ⟨g, Subtype.ext <| Prod.ext
      (Module.IFlag.toPosetFiltration_injective <| hL₁.smul_eq_of_map_eq hL₂ fun m ↦ ?_)
      (Module.IFlag.toPosetFiltration_injective <| hR₁.smul_eq_of_map_eq hR₂ fun m ↦ ?_)⟩
    · by_cases hm : Order.IsSuccessorElem m
      · rw [← adaptedBasisOfGradation_span hL₂ hf₂ ⟨m, hm⟩, Submodule.map_span,
          Set.image_singleton, hgb ⟨m, hm⟩, adaptedBasisOfGradation_span hL₁ hf₁ ⟨m, hm⟩]
      · rw [Module.IFlag.gradation_eq_bot_of_not_isSuccessorElem hL₂ hm, Submodule.map_bot,
          Module.IFlag.gradation_eq_bot_of_not_isSuccessorElem hL₁ hm]
    · by_cases hm : Order.IsSuccessorElem m
      · rw [projRightGradation_eq_span_adaptedBasis hC₂ hL₂ hf₂ ⟨m, hm⟩, ← hfw,
          projRightGradation_eq_span_adaptedBasis hC₁ hL₁ hf₁ ⟨m, hm⟩, Submodule.map_span,
          Set.image_singleton, hgb]
      · rw [Module.IFlag.gradation_eq_bot_of_not_isSuccessorElem hR₂ hm, Submodule.map_bot,
          Module.IFlag.gradation_eq_bot_of_not_isSuccessorElem hR₁ hm]
  · obtain ⟨b⟩ := hb; obtain ⟨p, hp⟩ := exists_crpFree_of_perm b w; exact ⟨Quotient.mk _ p, hp⟩
/-- Theorem: for `[OrderTop I]`, `[Nontrivial R]`, and
free `M` of rank `|I_s|`, `[E, F] ↦ w_{E, F}` gives `GL(M) \ CRP_I^free(M) ≃ Perm(I_s)`. -/
noncomputable def crpFreeOrbitEquivPerm [Nontrivial R] [OrderTop I]
    (hb : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) R M)) :
    Quotient (MulAction.orbitRel (M ≃ₗ[R] M) (CRPFree R M I)) ≃
      Equiv.Perm (Order.SuccessorSubtype I) :=
  Equiv.ofBijective crpFreeOrbitToPerm (bijective_crpFreeOrbitToPerm hb)
@[simp] theorem crpFreeOrbitEquivPerm_mk [Nontrivial R] [OrderTop I]
    (hb : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) R M)) (p : CRPFree R M I) :
    crpFreeOrbitEquivPerm hb (Quotient.mk _ p) = relPosEquiv p.2.inConstantRelativePosition := rfl
end RelativePositionOrbits
section VectorSpaceOrbits
/-- Equivalence of orbit quotients `G \ α ≃ G \ { x // P x }` when `P` holds everywhere. -/
def quotientOrbitSubtypeEquivOfForall {G α : Type*} [Group G] [MulAction G α] {P : α → Prop}
    [MulAction G { x : α // P x }] (hP : ∀ x : α, P x)
    (hsmul : ∀ (g : G) (x : { x : α // P x }), ((g • x : { x : α // P x }) : α) = g • x.1) :
    Quotient (MulAction.orbitRel G α) ≃ Quotient (MulAction.orbitRel G { x : α // P x }) :=
  ⟨Quotient.lift (fun x ↦ Quotient.mk _ ⟨x, hP x⟩) fun _ x₂ ⟨g, h⟩ ↦
      h ▸ Quotient.sound ⟨g, Subtype.ext (hsmul g ⟨x₂, hP x₂⟩)⟩,
   Quotient.lift (fun x ↦ Quotient.mk _ x.1) fun _ x₂ ⟨g, h⟩ ↦
      h ▸ Quotient.sound ⟨g, (hsmul g x₂).symm⟩,
   Quotient.ind fun _ ↦ rfl, Quotient.ind fun _ ↦ rfl⟩
lemma nonempty_basis_of_rank_eq.{u, v} {K : Type u} {V I : Type v} [Field K] [AddCommGroup V]
    [Module K V] [PartialOrder I]
    (hrank : Module.rank K V = Cardinal.mk (Order.SuccessorSubtype I)) :
    Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) K V) :=
  let b₀ := _root_.Module.Basis.ofVectorSpace K V
  let ⟨e⟩ := Cardinal.eq.mp (b₀.mk_eq_rank''.trans hrank); ⟨b₀.reindex e⟩
/-- Vector-space corollary of `\label{thm: relative position orbits}` (basis form). -/
noncomputable def flagPairOrbitEquivPermOfBasis {K V I : Type*} [Field K] [AddCommGroup V]
    [Module K V] [LinearOrder I] [WellFoundedLT I] [OrderTop I]
    (hb : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) K V)) :
    Quotient (MulAction.orbitRel (V ≃ₗ[K] V) (Module.IFlag K V I × Module.IFlag K V I)) ≃
      Equiv.Perm (Order.SuccessorSubtype I) :=
  (quotientOrbitSubtypeEquivOfForall (fun pq ↦ inConstantFreeRelativePosition_of_field pq.1 pq.2)
    fun _ _ ↦ rfl).trans (crpFreeOrbitEquivPerm hb)
/-- Vector-space corollary of `\label{thm: relative position orbits}`: if `dim_K V = |I_s|` and
`[OrderTop I]`, then `GL(V) \ (Fl_I(V) × Fl_I(V)) ≃ Perm(I_s)`. -/
noncomputable def flagPairOrbitEquivPerm.{u, v} {K : Type u} {V I : Type v} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder I] [WellFoundedLT I] [OrderTop I]
    (hrank : Module.rank K V = Cardinal.mk (Order.SuccessorSubtype I)) :
    Quotient (MulAction.orbitRel (V ≃ₗ[K] V) (Module.IFlag K V I × Module.IFlag K V I)) ≃
      Equiv.Perm (Order.SuccessorSubtype I) :=
  flagPairOrbitEquivPermOfBasis (nonempty_basis_of_rank_eq hrank)
end VectorSpaceOrbits
section FlagBruhatDecomposition
variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I] [WellFoundedLT I]
/-- The set `CRP_I(M, E)` of `I`-flags in `M` in constant relative position with `E`. -/
abbrev CRPWith (E : Module.IFlag R M I) : Type _ :=
  { F : Module.IFlag R M I // InConstantRelativePosition F E }
/-- The Borel stabilizer subgroup `B_E = Stab_{GL(M)}(E)` of an `I`-flag `E`. -/
abbrev flagStabilizer (E : Module.IFlag R M I) : Subgroup (M ≃ₗ[R] M) := MulAction.stabilizer _ E
theorem mem_flagStabilizer_iff {E : Module.IFlag R M I} {b : M ≃ₗ[R] M} :
    b ∈ flagStabilizer E ↔ b • E = E := Iff.rfl
/-- Left action of `B_E` on `CRP_I(M, E)`. -/
scoped instance instMulActionFlagStabilizerCRPWith (E : Module.IFlag R M I) :
    MulAction (flagStabilizer E) (CRPWith E) where
  smul b F := ⟨b.1 • F.1, by have h := F.2.smul b.1; rwa [b.2] at h⟩
  one_smul F := Subtype.ext (one_smul (M ≃ₗ[R] M) F.1)
  mul_smul b₁ b₂ F := Subtype.ext (mul_smul b₁.1 b₂.1 F.1)
@[simp] theorem coe_smul_crpWith {E : Module.IFlag R M I} (b : flagStabilizer E) (F : CRPWith E) :
    ((b • F : CRPWith E) : Module.IFlag R M I) = b.1 • F.1 := rfl
/-- Greatest element of `I` extracted from an `I`-flag over a nontrivial ring. -/
@[instance_reducible] noncomputable def orderTopOfIFlag [Nontrivial R]
    (E : Module.IFlag R M I) : OrderTop I :=
  { top := E.exists_greatest_eq_top.choose, le_top := E.exists_greatest_eq_top.choose_spec.1 }
/-- Orbit-invariant relative-position map `B_E \ CRP_I(M, E) → Perm(I_s)`. -/
noncomputable def bruhatDecompositionToPerm (E : Module.IFlag R M I) :
    Quotient (MulAction.orbitRel (flagStabilizer E) (CRPWith E)) →
      Equiv.Perm (Order.SuccessorSubtype I) :=
  Quotient.lift (fun F : CRPWith E ↦ relPosEquiv F.2) fun _ F₂ ⟨b, h⟩ ↦
    h ▸ (relPosEquiv_congr_right b.2 (F₂.2.smul b.1) (b • F₂).2).symm.trans
      (relPosEquiv_smul F₂.2 b.1)
lemma bijective_bruhatDecompositionToPerm_aux [Nontrivial R] [instTop : OrderTop I]
    (hb : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) R M)) {E : Module.IFlag R M I}
    (hE : E.IsSuccessivelyFree) : Function.Bijective (bruhatDecompositionToPerm E) := by
  refine ⟨?_, fun w ↦ ?_⟩
  · refine Quotient.ind₂ fun F₁ F₂ hfw ↦ Quotient.sound ?_
    change relPosEquiv F₁.2 = relPosEquiv F₂.2 at hfw
    have hFree₁ := F₁.2.isSuccessivelyFree_iff_inConstantFreeRelativePosition.mp hE
    have hFree₂ := F₂.2.isSuccessivelyFree_iff_inConstantFreeRelativePosition.mp hE
    obtain ⟨g, hg⟩ := Quotient.exact <| (crpFreeOrbitEquivPerm hb).injective
      (by simpa only [crpFreeOrbitEquivPerm_mk] using hfw :
        crpFreeOrbitEquivPerm hb ⟦⟨(F₁.1, E), hFree₁⟩⟧ =
          crpFreeOrbitEquivPerm hb ⟦⟨(F₂.1, E), hFree₂⟩⟧)
    have hg' := Prod.mk.inj (congrArg Subtype.val hg); exact ⟨⟨g, hg'.2⟩, Subtype.ext hg'.1⟩
  · obtain ⟨q, hq⟩ := (crpFreeOrbitEquivPerm hb).surjective w; obtain ⟨p, rfl⟩ := q.exists_rep
    have hSF :=
      p.2.inConstantRelativePosition.isSuccessivelyFree_iff_inConstantFreeRelativePosition.mpr p.2
    obtain ⟨g, hg⟩ := exists_linearEquiv_smul_eq hSF hE
    have hp_smul : InConstantRelativePosition (g • p.1.1) E := by
      have h0 := p.2.inConstantRelativePosition.smul g; rwa [hg] at h0
    refine ⟨Quotient.mk _ ⟨g • p.1.1, hp_smul⟩, ?_⟩; change relPosEquiv hp_smul = w
    rw [← hq, crpFreeOrbitEquivPerm_mk, ← relPosEquiv_smul p.2.inConstantRelativePosition g]
    exact (relPosEquiv_congr_right hg (p.2.inConstantRelativePosition.smul g) hp_smul).symm
/-- Theorem: for `[Nontrivial R]`, free `M` of rank
`|I_s|`, and successively free `E`, `[F] ↦ w_{F, E}` gives `B_E \ CRP_I(M, E) ≃ Perm(I_s)`. -/
noncomputable def bruhatDecompositionEquivPerm [Nontrivial R]
    (hb : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) R M))
    {E : Module.IFlag R M I} (hE : E.IsSuccessivelyFree) :
    Quotient (MulAction.orbitRel (flagStabilizer E) (CRPWith E)) ≃
      Equiv.Perm (Order.SuccessorSubtype I) :=
  Equiv.ofBijective (bruhatDecompositionToPerm E)
    (bijective_bruhatDecompositionToPerm_aux (instTop := orderTopOfIFlag E) hb hE)
@[simp] theorem bruhatDecompositionEquivPerm_mk [Nontrivial R]
    (hb : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) R M))
    {E : Module.IFlag R M I} (hE : E.IsSuccessivelyFree) (F : CRPWith E) :
    bruhatDecompositionEquivPerm hb hE (Quotient.mk _ F) = relPosEquiv F.2 := rfl
end FlagBruhatDecomposition
/-- Corollary (`\label{cor: the bruhat decomposition for vector spaces}`, basis form). -/
noncomputable def bruhatDecompositionVectorSpaceOfBasis {K V I : Type*} [Field K] [AddCommGroup V]
    [Module K V] [LinearOrder I] [WellFoundedLT I]
    (hb : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) K V)) (E : Module.IFlag K V I) :
    Quotient (MulAction.orbitRel (flagStabilizer E) (Module.IFlag K V I)) ≃
      Equiv.Perm (Order.SuccessorSubtype I) :=
  (quotientOrbitSubtypeEquivOfForall (fun F ↦ inConstantRelativePosition_of_field F E)
    fun _ _ ↦ rfl).trans (bruhatDecompositionEquivPerm hb (isSuccessivelyFree_of_field E))
/-- Corollary: over a field `K`, if
`dim_K V = |I_s|`, then for any `I`-flag `E`, `B_E \ Fl_I(V) ≃ Perm(I_s)`. -/
noncomputable def bruhatDecompositionVectorSpace.{u, v} {K : Type u} {V I : Type v} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder I] [WellFoundedLT I]
    (hrank : Module.rank K V = Cardinal.mk (Order.SuccessorSubtype I)) (E : Module.IFlag K V I) :
    Quotient (MulAction.orbitRel (flagStabilizer E) (Module.IFlag K V I)) ≃
      Equiv.Perm (Order.SuccessorSubtype I) :=
  bruhatDecompositionVectorSpaceOfBasis (nonempty_basis_of_rank_eq hrank) E
section GeneralLinearBruhatDecomposition
variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I] [WellFoundedLT I]
/-- The subset `GL_E(M) = { g ∈ GL(M) | g • E ∈ CRP_I(M, E) }`. -/
abbrev glRelativeSet (E : Module.IFlag R M I) : Type _ :=
  { g : M ≃ₗ[R] M // InConstantRelativePosition (g • E) E }
/-- Double-coset action of `B_E × B_E` on `GL(M)` via `(b, c) • g = b * g * c⁻¹`. -/
scoped instance instMulActionDoubleCosetLinearEquiv (E : Module.IFlag R M I) :
    MulAction (flagStabilizer E × flagStabilizer E) (M ≃ₗ[R] M) where
  smul bc g := bc.1.1 * g * bc.2.1⁻¹
  one_smul g := by change (1 : M ≃ₗ[R] M) * g * (1 : M ≃ₗ[R] M)⁻¹ = g; simp
  mul_smul bc₁ bc₂ g := by
    change (bc₁.1.1 * bc₂.1.1) * g * (bc₁.2.1 * bc₂.2.1)⁻¹ =
      bc₁.1.1 * (bc₂.1.1 * g * bc₂.2.1⁻¹) * bc₁.2.1⁻¹; simp [mul_inv_rev, mul_assoc]
/-- Double-coset action of `B_E × B_E` on `GL_E(M)` via `(b, c) • g = b * g * c⁻¹`. -/
scoped instance instMulActionDoubleCosetGLRelativeSet (E : Module.IFlag R M I) :
    MulAction (flagStabilizer E × flagStabilizer E) (glRelativeSet E) where
  smul bc g := ⟨bc.1.1 * g.1 * bc.2.1⁻¹, by
    rw [mul_smul, mul_smul, (flagStabilizer E).inv_mem bc.2.2]
    have hb := g.2.smul bc.1.1; rwa [bc.1.2] at hb⟩
  one_smul g := Subtype.ext (one_smul (flagStabilizer E × flagStabilizer E) g.1)
  mul_smul bc₁ bc₂ g := Subtype.ext (mul_smul bc₁ bc₂ g.1)
/-- Map `B_E \ GL_E(M) / B_E → B_E \ CRP_I(M, E)` induced by `g ↦ g • E`. -/
noncomputable def glRelativeOrbitToCRPWith (E : Module.IFlag R M I) :
    Quotient (MulAction.orbitRel (flagStabilizer E × flagStabilizer E) (glRelativeSet E)) →
      Quotient (MulAction.orbitRel (flagStabilizer E) (CRPWith E)) :=
  Quotient.lift (fun g : glRelativeSet E ↦ Quotient.mk _ ⟨g.1 • E, g.2⟩)
    fun g₁ g₂ ⟨⟨b, c⟩, h⟩ ↦ Quotient.sound ⟨b, Subtype.ext <| by
      have hval : b.1 * g₂.1 * c.1⁻¹ = g₁.1 := congrArg Subtype.val h
      change b.1 • (g₂.1 • E) = g₁.1 • E
      rw [← hval, mul_smul, mul_smul, (flagStabilizer E).inv_mem c.2]⟩
lemma bijective_glRelativeOrbitToCRPWith [Nontrivial R] {E : Module.IFlag R M I}
    (hE : E.IsSuccessivelyFree) : Function.Bijective (glRelativeOrbitToCRPWith E) := by
  refine ⟨?_, fun q ↦ ?_⟩
  · refine Quotient.ind₂ fun g₁ g₂ hφ ↦ Quotient.sound ?_
    obtain ⟨b, hb_eq⟩ := Quotient.exact hφ
    have hb_val : b.1 • (g₂.1 • E) = g₁.1 • E := congrArg Subtype.val hb_eq
    have hc_mem : g₁.1⁻¹ * b.1 * g₂.1 ∈ flagStabilizer E := by
      change (g₁.1⁻¹ * b.1 * g₂.1) • E = E; rw [mul_smul, mul_smul, hb_val, inv_smul_smul]
    refine ⟨(b, ⟨g₁.1⁻¹ * b.1 * g₂.1, hc_mem⟩), Subtype.ext ?_⟩
    change b.1 * g₂.1 * (g₁.1⁻¹ * b.1 * g₂.1)⁻¹ = g₁.1; simp [mul_inv_rev, mul_assoc]
  · obtain ⟨F, rfl⟩ := Quotient.exists_rep q
    obtain ⟨g, hg⟩ := exists_linearEquiv_smul_eq hE (F.2.isSuccessivelyFree_iff.mp hE)
    refine ⟨Quotient.mk _ ⟨g, hg.symm ▸ F.2⟩, Quotient.sound ⟨1, Subtype.ext ?_⟩⟩
    change (1 : M ≃ₗ[R] M) • F.1 = g • E; rw [one_smul, hg]
/-- Theorem: for `[Nontrivial R]`, free
`M` of rank `|I_s|`, and successively free `E`, `B_E \ GL_E(M) / B_E ≃ Perm(I_s)`. -/
noncomputable def generalLinearBruhatEquivPerm [Nontrivial R]
    (hb : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) R M))
    {E : Module.IFlag R M I} (hE : E.IsSuccessivelyFree) :
    Quotient (MulAction.orbitRel (flagStabilizer E × flagStabilizer E) (glRelativeSet E)) ≃
      Equiv.Perm (Order.SuccessorSubtype I) :=
  (Equiv.ofBijective (glRelativeOrbitToCRPWith E)
    (bijective_glRelativeOrbitToCRPWith hE)).trans (bruhatDecompositionEquivPerm hb hE)
@[simp] theorem generalLinearBruhatEquivPerm_mk [Nontrivial R]
    (hb : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) R M))
    {E : Module.IFlag R M I} (hE : E.IsSuccessivelyFree) (g : glRelativeSet E) :
    generalLinearBruhatEquivPerm hb hE (Quotient.mk _ g) = relPosEquiv g.2 := rfl
end GeneralLinearBruhatDecomposition
/-- Vector-space corollary of `\label{thm: the general linear bruhat decomposition}` (basis). -/
noncomputable def generalLinearBruhatVectorSpaceOfBasis {K V I : Type*} [Field K] [AddCommGroup V]
    [Module K V] [LinearOrder I] [WellFoundedLT I]
    (hb : Nonempty (_root_.Module.Basis (Order.SuccessorSubtype I) K V)) (E : Module.IFlag K V I) :
    Quotient (MulAction.orbitRel (flagStabilizer E × flagStabilizer E) (V ≃ₗ[K] V)) ≃
      Equiv.Perm (Order.SuccessorSubtype I) :=
  (quotientOrbitSubtypeEquivOfForall (fun g ↦ inConstantRelativePosition_of_field (g • E) E)
    fun _ _ ↦ rfl).trans (generalLinearBruhatEquivPerm hb (isSuccessivelyFree_of_field E))
/-- Vector-space corollary of `\label{thm: the general linear bruhat decomposition}`: over a field
`K`, if `dim_K V = |I_s|`, then for any `I`-flag `E`, `B_E \ GL(V) / B_E ≃ Perm(I_s)`. -/
noncomputable def generalLinearBruhatVectorSpace.{u, v} {K : Type u} {V I : Type v} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder I] [WellFoundedLT I]
    (hrank : Module.rank K V = Cardinal.mk (Order.SuccessorSubtype I)) (E : Module.IFlag K V I) :
    Quotient (MulAction.orbitRel (flagStabilizer E × flagStabilizer E) (V ≃ₗ[K] V)) ≃
      Equiv.Perm (Order.SuccessorSubtype I) :=
  generalLinearBruhatVectorSpaceOfBasis (nonempty_basis_of_rank_eq hrank) E
end Papers.arxiv_2112_00327
end
