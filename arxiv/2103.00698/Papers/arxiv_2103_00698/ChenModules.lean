module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Kuroda, Tran Giang Nam, "Anick type
   automorphisms and new irreducible representations of Leavitt path algebras",
   arXiv:2103.00698v1, https://arxiv.org/abs/2103.00698v1, DOI: https://doi.org/10.4171/jncg/489.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2103_00698.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt

/-!
# Chen Simple Modules, Endomorphism Rings, and Non-Finite-Presentation (`arXiv:2103.00698`)

Formalizes Chen's infinite-path modules $V_{[p]}$ over `LPAUnitization K V` and unital
`RowFiniteLeavittPathAlgebra K V`: simplicity (`isSimpleModule_chenModule*`), endomorphism algebra
(`chenModule*EndAlgEquiv`, plus `isEmpty_chenModule_linearEnd_ringEquiv_weightedRoseTwo` refuting
the typo `$End_K(V_{[p]}) \cong K$` at `main.tex:377`; see `README.md#formalization-notes`),
tail-equivalence criteria
(`nonempty_chenModule_*Equiv_iff_tailEquiv`, `chenSubmodule_eq_iff_tailEquiv`), and irrational
non-finite-presentation (`not_finitePresentation_chenModule_*`, `roseIrrationalRay`).
Source: `main.tex` lines 364–380, 389, 570–578 (`arXiv:2103.00698`).
-/

public section

universe u v w

namespace Papers.arxiv_2103_00698

open Quiver Quiver.RowFiniteLeavittPathAlgebra

/-! ### 1. Ambient Chen space, Chen module $V_{[p]}$, basis, and action formulas -/

/-- Ambient $K$-module `InfinitePath V →₀ K` spanned by all infinite rays in `V`. -/
@[ext] structure AmbientChenSpace (K : Type w) [CommRing K] (V : Type u) [Quiver.{v} V] :
    Type (max u v w) where
  /-- Underlying finitely-supported coordinate function `InfinitePath V →₀ K`. -/
  toFinsupp : InfinitePath V →₀ K

section AmbientBase
variable (K : Type w) [CommRing K] (V : Type u) [Quiver.{v} V]
/-- Additive group structure on `AmbientChenSpace K V`. -/
noncomputable instance instAddCommGroupAmbientChenSpace : AddCommGroup (AmbientChenSpace K V) :=
  Equiv.addCommGroup ⟨AmbientChenSpace.toFinsupp, AmbientChenSpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- $K$-module structure on `AmbientChenSpace K V`. -/
noncomputable instance instModuleKAmbientChenSpace : Module K (AmbientChenSpace K V) :=
  AddEquiv.module K
    ⟨⟨AmbientChenSpace.toFinsupp, AmbientChenSpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private noncomputable def ambientToFinsupp : AmbientChenSpace K V ≃ₗ[K] (InfinitePath V →₀ K) :=
  ⟨⟨⟨AmbientChenSpace.toFinsupp, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, .mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
end AmbientBase

/-- Standard ray basis vector `[q]` inside `AmbientChenSpace K V`. -/
noncomputable def ambientBasisVec (K : Type w) [CommRing K] {V : Type u} [Quiver.{v} V]
    (q : InfinitePath V) : AmbientChenSpace K V := ⟨Finsupp.single q 1⟩

section AmbientOps
variable {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
private noncomputable def ambientLiftEnd (f : InfinitePath V → AmbientChenSpace K V) :
    Module.End K (AmbientChenSpace K V) :=
  (Finsupp.linearCombination K f).comp (ambientToFinsupp K V).toLinearMap
private lemma ambientLiftEnd_basis (f : InfinitePath V → AmbientChenSpace K V) (q) :
    ambientLiftEnd f (ambientBasisVec K q) = f q :=
  (Finsupp.linearCombination_single K (1 : K) q).trans (one_smul K (f q))
private lemma ambientEnd_ext {T₁ T₂ : Module.End K (AmbientChenSpace K V)}
    (h : ∀ q, T₁ (ambientBasisVec K q) = T₂ (ambientBasisVec K q)) : T₁ = T₂ := by
  have hc : T₁.comp (ambientToFinsupp K V).symm.toLinearMap =
      T₂.comp (ambientToFinsupp K V).symm.toLinearMap := Finsupp.lhom_ext fun q c ↦ by
    have hs : (ambientToFinsupp K V).symm (Finsupp.single q c) = c • ambientBasisVec K q :=
      AmbientChenSpace.ext (by change Finsupp.single q c = c • Finsupp.single q (1 : K); simp)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hs, map_smul, h q]
  ext x a; exact congrArg (·.toFinsupp a) (LinearMap.congr_fun hc (ambientToFinsupp K V x))
private noncomputable def chenVertexOp (u : V) : Module.End K (AmbientChenSpace K V) :=
  let _ := Classical.propDecidable
  ambientLiftEnd fun q ↦ if u = q.vertex 0 then ambientBasisVec K q else 0
private noncomputable def chenArrowOp {a b : V} (e : a ⟶ b) : Module.End K (AmbientChenSpace K V) :=
  let _ := Classical.propDecidable
  ambientLiftEnd fun q ↦ if h : b = q.vertex 0 then ambientBasisVec K (q.cons (e.cast rfl h)) else 0
private noncomputable def chenGhostOp {a b : V} (e : a ⟶ b) : Module.End K (AmbientChenSpace K V) :=
  let _ := Classical.propDecidable; ambientLiftEnd fun q ↦
    if (⟨q.vertex 0, q.vertex 1, q.arrow 0⟩ : Quiver.Total V) = ⟨a, b, e⟩
      then ambientBasisVec K (q.drop 1) else 0
private lemma cons_total_eq {a b : V} (e : a ⟶ b) (q : InfinitePath V) (hb : b = q.vertex 0) :
    (⟨(q.cons (e.cast rfl hb)).vertex 0, (q.cons (e.cast rfl hb)).vertex 1,
      (q.cons (e.cast rfl hb)).arrow 0⟩ : Quiver.Total V) = ⟨a, b, e⟩ :=
  Quiver.Total.ext rfl hb.symm (Hom.cast_heq rfl hb e)
private lemma star_eq_of_total_eq {u : V} {x y : Quiver.Star u}
    (h : (⟨u, x.1, x.2⟩ : Quiver.Total V) = ⟨u, y.1, y.2⟩) : x = y :=
  Sigma.ext (Quiver.Total.mk.inj h).2.1 (Quiver.Total.mk.inj h).2.2
private lemma cons_drop_succ_eq (α : InfinitePath V) (d : ℕ) :
    (α.drop (d + 1)).cons ((α.arrow d).cast rfl (α.head_drop (d + 1)).symm) = α.drop d := by
  refine InfinitePath.ext_of_heq (fun n ↦ ?_) (fun n ↦ ?_)
  · cases n with | zero => simp | succ n => simp [Nat.add_assoc, Nat.add_comm 1 d]
  · cases n with
    | zero =>
      rw [InfinitePath.cons_arrow_zero]; exact (Hom.cast_heq _ _ _).trans <|
        (((Nat.zero_add d).symm ▸ HEq.rfl : α.arrow (0 + d) ≍ α.arrow d).symm).trans
          (α.drop_arrow_heq d 0).symm
    | succ n =>
      rw [InfinitePath.cons_arrow_succ]; exact (α.drop_arrow_heq (d + 1) n).trans <|
        ((by omega : n + (d + 1) = (n + 1) + d) ▸ HEq.rfl :
          α.arrow (n + (d + 1)) ≍ α.arrow ((n + 1) + d)).trans (α.drop_arrow_heq d (n + 1)).symm
end AmbientOps

/-- Non-unital $K$-algebra representation of `RowFiniteLeavittPathAlgebra K V` on
`AmbientChenSpace K V` realizing Chen's vertex, real-edge, and ghost-edge operators. -/
noncomputable def ambientLPARep (K : Type w) [CommRing K] (V : Type u) [Quiver.{v} V] :
    RowFiniteLeavittPathAlgebra K V →ₙₐ[K] Module.End K (AmbientChenSpace K V) :=
  RowFiniteLeavittPathAlgebra.lift (chenVertexOp (K := K))
    (fun _ _ e ↦ chenArrowOp (K := K) e) (fun _ _ e ↦ chenGhostOp (K := K) e)
    (fun _ ↦ ambientEnd_ext fun q ↦ by
      simp only [chenVertexOp, mul_apply_eq_comp, ambientLiftEnd_basis]
      split_ifs with h <;> simp [ambientLiftEnd_basis, h])
    (fun _ _ huv ↦ ambientEnd_ext fun q ↦ by
      simp only [chenVertexOp, mul_apply_eq_comp, LinearMap.zero_apply, ambientLiftEnd_basis]
      split_ifs with hv <;> [subst hv; skip] <;> simp [ambientLiftEnd_basis, huv])
    (fun _ _ _ ↦ ambientEnd_ext fun q ↦ by
      simp only [chenArrowOp, chenVertexOp, mul_apply_eq_comp, ambientLiftEnd_basis]
      split_ifs <;> simp [ambientLiftEnd_basis])
    (fun _ _ _ ↦ ambientEnd_ext fun q ↦ by
      simp only [chenVertexOp, chenArrowOp, mul_apply_eq_comp, ambientLiftEnd_basis]
      split_ifs with hb <;> simp [ambientLiftEnd_basis, hb])
    (fun _ _ _ ↦ ambientEnd_ext fun q ↦ by
      simp only [chenGhostOp, chenVertexOp, mul_apply_eq_comp, ambientLiftEnd_basis]
      split_ifs with ht
      · exact (ambientLiftEnd_basis _ _).trans
          (ite_eq_left ((q.drop_vertex_zero 1).symm ▸ (Quiver.Total.mk.inj ht).2.1.symm))
      · exact map_zero _)
    (fun _ _ _ ↦ ambientEnd_ext fun q ↦ by
      rw [mul_apply_eq_comp]; dsimp [chenVertexOp, chenGhostOp]; rw [ambientLiftEnd_basis]
      split_ifs with ha
      · rw [ambientLiftEnd_basis]
      · rw [map_zero, ambientLiftEnd_basis, ite_eq_right fun h ↦ ha (Quiver.Total.mk.inj h).1.symm])
    (fun _ _ e ↦ ambientEnd_ext fun q ↦ by
      simp only [chenArrowOp, chenGhostOp, chenVertexOp, mul_apply_eq_comp, ambientLiftEnd_basis]
      split_ifs with hb
      · rw [ambientLiftEnd_basis, ite_eq_left (cons_total_eq e q hb), InfinitePath.drop_one_cons]
      · exact map_zero _)
    (fun _ _ y hxy ↦ ambientEnd_ext fun q ↦ by
      simp only [chenArrowOp, chenGhostOp, mul_apply_eq_comp, LinearMap.zero_apply,
        ambientLiftEnd_basis]; split_ifs with hy
      · rw [ambientLiftEnd_basis, ite_eq_right fun ht ↦
          hxy (star_eq_of_total_eq ((cons_total_eq y.2 q hy).symm.trans ht)).symm]
      · exact map_zero _)
    (fun u _ ↦ ambientEnd_ext fun q ↦ by
      simp only [LinearMap.sum_apply, chenVertexOp, ambientLiftEnd_basis]; split_ifs with huq
      · let x₀ : Quiver.Star u := ⟨q.vertex 1, (q.arrow 0).cast huq.symm rfl⟩
        have ht0 : (⟨q.vertex 0, q.vertex 1, q.arrow 0⟩ : Quiver.Total V) = ⟨u, x₀.1, x₀.2⟩ :=
          Quiver.Total.ext huq.symm rfl (Hom.cast_heq huq.symm rfl (q.arrow 0)).symm
        rw [Finset.sum_eq_single x₀ (fun x _ hxx₀ ↦ by
          simp only [mul_apply_eq_comp, chenGhostOp, ambientLiftEnd_basis,
            ite_eq_right fun ht ↦ hxx₀ (star_eq_of_total_eq (ht0.symm.trans ht)).symm, map_zero])
          (fun h ↦ False.elim (h (by simp))), mul_apply_eq_comp]
        dsimp [chenGhostOp, chenArrowOp]; rw [ambientLiftEnd_basis, ite_eq_left ht0,
          ambientLiftEnd_basis, dite_eq_left (q.drop_vertex_zero 1).symm]
        refine congrArg (ambientBasisVec K) ?_; cases huq; simpa [x₀] using cons_drop_succ_eq q 0
      · exact Finset.sum_eq_zero fun x _ ↦ by
          simp only [mul_apply_eq_comp, chenGhostOp, ambientLiftEnd_basis,
            ite_eq_right fun ht ↦ huq (Quiver.Total.mk.inj ht).1.symm, map_zero])

/-- Unital $K$-algebra representation of `LPAUnitization K V` on `AmbientChenSpace K V`. -/
noncomputable def ambientUnitizationRep (K : Type w) [CommRing K] (V : Type u) [Quiver.{v} V] :
    LPAUnitization K V →ₐ[K] Module.End K (AmbientChenSpace K V) :=
  Unitization.lift (ambientLPARep K V)

section AmbientModuleInstances
variable (K : Type w) [CommRing K] (V : Type u) [Quiver.{v} V]
/-- Left `LPAUnitization K V`-module structure on `AmbientChenSpace K V`. -/
noncomputable instance instModuleLPAUnitizationAmbientChenSpace :
    Module (LPAUnitization K V) (AmbientChenSpace K V) :=
  Module.compHom (AmbientChenSpace K V) (ambientUnitizationRep K V).toRingHom
/-- Scalar tower between `K` and `LPAUnitization K V` on `AmbientChenSpace K V`. -/
instance instIsScalarTowerKLPAUnitizationAmbientChenSpace :
    IsScalarTower K (LPAUnitization K V) (AmbientChenSpace K V) := ⟨fun r x v ↦ by
  change ambientUnitizationRep K V (r • x) v = _; rw [map_smul, LinearMap.smul_apply]; rfl⟩
/-- Commutativity of `LPAUnitization K V` and `K` actions on `AmbientChenSpace K V`. -/
instance instSMulCommClassLPAUnitizationKAmbientChenSpace :
    SMulCommClass (LPAUnitization K V) K (AmbientChenSpace K V) :=
  ⟨fun x r v ↦ map_smul (ambientUnitizationRep K V x) r v⟩
/-- Commutativity of `K` and `LPAUnitization K V` actions on `AmbientChenSpace K V`. -/
instance instSMulCommClassKLPAUnitizationAmbientChenSpace :
    SMulCommClass K (LPAUnitization K V) (AmbientChenSpace K V) := SMulCommClass.symm _ _ _
end AmbientModuleInstances

section AmbientSubmoduleBuild
variable {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
private lemma inl_smul_ambient (r : K) (v : AmbientChenSpace K V) :
    (Unitization.inl r : LPAUnitization K V) • v = r • v := by
  change ambientUnitizationRep K V (algebraMap K _ r) v = _; rw [AlgHom.commutes]; rfl
private lemma inr_smul_ambient (a : RowFiniteLeavittPathAlgebra K V) (v : AmbientChenSpace K V) :
    (a : LPAUnitization K V) • v = ambientLPARep K V a v := by
  change Unitization.lift (ambientLPARep K V) (a : LPAUnitization K V) v = _; simp
private noncomputable def chenSpanSubmodule (p : InfinitePath V) :
    Submodule K (AmbientChenSpace K V) :=
  (Finsupp.supported K K {q | p.TailEquiv q}).comap (ambientToFinsupp K V).toLinearMap
private lemma mem_chenSpan_basis {p q : InfinitePath V} (hq : p.TailEquiv q) :
    ambientBasisVec K q ∈ chenSpanSubmodule (K := K) p :=
  (Finsupp.mem_supported K _).mpr <|
    (Finset.coe_subset.mpr Finsupp.support_single_subset).trans (by simpa)
private lemma ambient_eq_sum_basis (w : AmbientChenSpace K V) :
    w = ∑ q ∈ w.toFinsupp.support, w.toFinsupp q • ambientBasisVec K q := by
  apply AmbientChenSpace.ext; conv_lhs => rw [← Finsupp.sum_single w.toFinsupp, Finsupp.sum]
  rw [show (∑ q ∈ w.toFinsupp.support, w.toFinsupp q • ambientBasisVec K q).toFinsupp =
    ∑ q ∈ w.toFinsupp.support, w.toFinsupp q • Finsupp.single q (1 : K) from
      map_sum (ambientToFinsupp K V) _ _]
  exact Finset.sum_congr rfl fun q _ ↦ by simp [Finsupp.smul_single]
private lemma inr_smul_mem_chenSpan_of {p : InfinitePath V} {g : RowFiniteLeavittPathAlgebra K V}
    (hg : ∀ q, p.TailEquiv q →
      ambientLPARep K V g (ambientBasisVec K q) ∈ chenSpanSubmodule (K := K) p)
    {w : AmbientChenSpace K V} (hw : w ∈ chenSpanSubmodule (K := K) p) :
    (g : LPAUnitization K V) • w ∈ chenSpanSubmodule (K := K) p := by
  rw [inr_smul_ambient, ambient_eq_sum_basis w, map_sum]
  exact Submodule.sum_mem _ fun q hq ↦ by
    rw [map_smul]; exact Submodule.smul_mem _ _ (hg q ((Finsupp.mem_supported K _).mp hw hq))
private lemma realOrGhostPath_smul_mem_chenSpan (p : InfinitePath V) {a b : V} (μ : Path a b)
    {v : AmbientChenSpace K V} (hv : v ∈ chenSpanSubmodule (K := K) p) :
    ((realPath (k := K) μ : LPAUnitization K V) • v ∈ chenSpanSubmodule (K := K) p) ∧
    ((ghostPath (k := K) μ : LPAUnitization K V) • v ∈ chenSpanSubmodule (K := K) p) := by
  induction μ generalizing v with
  | nil =>
    have h := inr_smul_mem_chenSpan_of (g := vertex a) (fun q hq ↦ by
      rw [ambientLPARep, lift_vertex]; dsimp [chenVertexOp]; rw [ambientLiftEnd_basis]
      split_ifs; exacts [mem_chenSpan_basis hq, Submodule.zero_mem _]) hv; exact ⟨h, h⟩
  | cons _ e ih =>
    have harr := inr_smul_mem_chenSpan_of (g := arrow e) (fun q hq ↦ by
      rw [ambientLPARep, lift_arrow]; dsimp [chenArrowOp]; rw [ambientLiftEnd_basis]
      split_ifs; exacts [mem_chenSpan_basis (hq.trans (q.tailEquiv_cons _).symm),
        Submodule.zero_mem _]) hv
    have hgh {w} (hw : w ∈ chenSpanSubmodule (K := K) p) := inr_smul_mem_chenSpan_of (g := ghost e)
      (fun q hq ↦ by
        rw [ambientLPARep, lift_ghost]; dsimp [chenGhostOp]; rw [ambientLiftEnd_basis]
        split_ifs
        · exact mem_chenSpan_basis (hq.trans (q.tailEquiv_drop 1))
        · exact Submodule.zero_mem _)
      hw
    exact ⟨by rw [realPath_cons, Unitization.inr_mul, mul_smul]; exact (ih harr).1,
      by rw [ghostPath_cons, Unitization.inr_mul, mul_smul]; exact hgh (ih hv).2⟩
end AmbientSubmoduleBuild

/-- The `LPAUnitization K V`-submodule of `AmbientChenSpace K V` spanned over $K$ by all rays
tail-equivalent to `p`. -/
noncomputable def chenSubmodule (K : Type w) [CommRing K] {V : Type u} [Quiver.{v} V]
    (p : InfinitePath V) : Submodule (LPAUnitization K V) (AmbientChenSpace K V) where
  carrier := (chenSpanSubmodule (K := K) p : Set (AmbientChenSpace K V))
  zero_mem' := Submodule.zero_mem _; add_mem' := Submodule.add_mem _
  smul_mem' x v hv := by
    induction x using Unitization.ind with
    | inl_add_inr r a =>
      rw [add_smul, inl_smul_ambient]; refine Submodule.add_mem _ (Submodule.smul_mem _ r hv) ?_
      have ha : a ∈ Submodule.span K (realGhostMonomialSet K V) := by
        rw [span_realGhostMonomialSet_eq_top]; trivial
      refine Submodule.span_induction (fun _ ⟨_, _, _, μ, ν, hmul⟩ ↦ ?_)
        (by rw [Unitization.inr_zero, zero_smul]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [Unitization.inr_add, add_smul]; exact Submodule.add_mem _ h₁ h₂)
        (fun c _ _ h ↦ by rw [Unitization.inr_smul, smul_assoc]; exact Submodule.smul_mem _ c h) ha
      rw [hmul, Unitization.inr_mul, mul_smul]
      exact (realOrGhostPath_smul_mem_chenSpan p μ (realOrGhostPath_smul_mem_chenSpan p ν hv).2).1

/-- The Chen module $V_{[p]}$ associated to an infinite ray $p \in E^\infty$. -/
abbrev ChenModule (K : Type w) [CommRing K] {V : Type u} [Quiver.{v} V] (p : InfinitePath V) :
    Type (max u v w) := ↥(chenSubmodule K p)

section ChenBasisAPI
variable (K : Type w) [CommRing K] {V : Type u} [Quiver.{v} V]
/-- Basis element `[q] ∈ V_{[p]}` attached to an infinite ray `q` satisfying `p.TailEquiv q`. -/
noncomputable def chenBasisElem (p q : InfinitePath V) (hq : p.TailEquiv q) : ChenModule K p :=
  ⟨ambientBasisVec K q, mem_chenSpan_basis hq⟩
/-- Canonical distinguished ray generator `[p] ∈ V_{[p]}`. -/
noncomputable def chenGen (p : InfinitePath V) : ChenModule K p := chenBasisElem K p p (.refl p)
/-- Definitional unfolding of `chenGen`. -/
theorem chenGen_def (p : InfinitePath V) : chenGen K p = chenBasisElem K p p (.refl p) := by rfl
private lemma chenBasisElem_congr {p q₁ q₂ : InfinitePath V} {h₁ : p.TailEquiv q₁}
    {h₂ : p.TailEquiv q₂} (h : q₁ = q₂) : chenBasisElem K p q₁ h₁ = chenBasisElem K p q₂ h₂ :=
  Subtype.ext (congrArg (ambientBasisVec K) h)
/-- Canonical $K$-basis of `ChenModule K p` indexed by `{q : InfinitePath V // p.TailEquiv q}`. -/
noncomputable def chenModuleBasis (p : InfinitePath V) :
    Module.Basis {q : InfinitePath V // p.TailEquiv q} K (ChenModule K p) :=
  Module.Basis.mk (v := fun q : {q // p.TailEquiv q} ↦ chenBasisElem K p q.1 q.2)
    (by
      exact LinearIndependent.of_comp ((chenSubmodule K p).restrictScalars K).subtype
        (((Finsupp.linearIndependent_single_one K (InfinitePath V)).comp Subtype.val
          Subtype.val_injective).map' (ambientToFinsupp K V).symm.toLinearMap (LinearEquiv.ker _)))
    fun x _ ↦ by
      have hx : x = ∑ q ∈ x.1.toFinsupp.support.attach, x.1.toFinsupp q.1 •
          chenBasisElem K p q.1 ((Finsupp.mem_supported K _).mp x.2 q.2) := by
        apply Subtype.ext; rw [Submodule.coe_sum]
        simpa [chenBasisElem] using (ambient_eq_sum_basis x.1).trans
          (Finset.sum_attach _ (fun q ↦ x.1.toFinsupp q • ambientBasisVec K q)).symm
      rw [hx]; exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ <|
        Submodule.subset_span ⟨⟨q.1, (Finsupp.mem_supported K _).mp x.2 q.2⟩, rfl⟩
@[simp] theorem chenModuleBasis_apply (p : InfinitePath V) (q : {q // p.TailEquiv q}) :
    chenModuleBasis K p q = chenBasisElem K p q.1 q.2 := Module.Basis.mk_apply _ _ q
@[simp] theorem chenModuleBasis_repr_chenBasisElem (p q : InfinitePath V) (hq : p.TailEquiv q) :
    (chenModuleBasis K p).repr (chenBasisElem K p q hq) = Finsupp.single ⟨q, hq⟩ 1 := by
  rw [← chenModuleBasis_apply K p ⟨q, hq⟩, Module.Basis.repr_self]
@[simp] theorem chenBasisElem_ne_zero [Nontrivial K] (p q : InfinitePath V) (hq : p.TailEquiv q) :
    chenBasisElem K p q hq ≠ 0 := by
  rw [← chenModuleBasis_apply K p ⟨q, hq⟩]; exact (chenModuleBasis K p).ne_zero ⟨q, hq⟩
@[simp] theorem chenGen_ne_zero [Nontrivial K] (p : InfinitePath V) : chenGen K p ≠ 0 :=
  chenBasisElem_ne_zero K p p (.refl p)
@[simp] theorem chenBasisElem_eq_iff [Nontrivial K] {p q₁ q₂ : InfinitePath V}
    (hq₁ : p.TailEquiv q₁) (hq₂ : p.TailEquiv q₂) :
    chenBasisElem K p q₁ hq₁ = chenBasisElem K p q₂ hq₂ ↔ q₁ = q₂ :=
  ⟨fun h ↦ by
    rw [← chenModuleBasis_apply K p ⟨q₁, hq₁⟩, ← chenModuleBasis_apply K p ⟨q₂, hq₂⟩] at h
    exact congrArg Subtype.val ((chenModuleBasis K p).injective h), fun h ↦ by subst h; rfl⟩
end ChenBasisAPI

section ActionLemmas
variable {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
@[simp] theorem vertex_inr_smul_chenBasisElem [DecidableEq V] (p q : InfinitePath V)
    (hq : p.TailEquiv q) (u : V) :
    (vertex (k := K) u : LPAUnitization K V) • chenBasisElem K p q hq =
      if u = q.head then chenBasisElem K p q hq else 0 := by
  apply Subtype.ext; change (vertex (k := K) u : LPAUnitization K V) • ambientBasisVec K q = _
  rw [inr_smul_ambient, ambientLPARep, lift_vertex]; dsimp [chenVertexOp]
  rw [ambientLiftEnd_basis, InfinitePath.head_def]; split_ifs <;> rfl
@[simp] theorem arrow_inr_smul_chenBasisElem [DecidableEq V] (p q : InfinitePath V)
    (hq : p.TailEquiv q) {a b : V} (e : a ⟶ b) :
    (arrow (k := K) e : LPAUnitization K V) • chenBasisElem K p q hq =
      if h : b = q.head then chenBasisElem K p (q.cons (e.cast rfl h))
        (hq.trans (q.tailEquiv_cons _).symm) else 0 := by
  apply Subtype.ext; change (arrow (k := K) e : LPAUnitization K V) • ambientBasisVec K q = _
  rw [inr_smul_ambient, ambientLPARep, lift_arrow]; dsimp [chenArrowOp]; rw [ambientLiftEnd_basis]
  by_cases h : b = q.head
  · rw [dite_eq_left h, dite_eq_left (h.trans q.head_def)]; rfl
  · rw [dite_eq_right h, dite_eq_right fun h' ↦ h (h'.trans q.head_def.symm)]; rfl
@[simp] theorem ghost_inr_smul_chenBasisElem (p q : InfinitePath V)
    (hq : p.TailEquiv q) {a b : V} (e : a ⟶ b) [DecidableEq (Quiver.Total V)] :
    (ghost (k := K) e : LPAUnitization K V) • chenBasisElem K p q hq =
      if (⟨q.vertex 0, q.vertex 1, q.arrow 0⟩ : Quiver.Total V) = ⟨a, b, e⟩ then
        chenBasisElem K p (q.drop 1) (hq.trans (q.tailEquiv_drop 1)) else 0 := by
  apply Subtype.ext; change (ghost (k := K) e : LPAUnitization K V) • ambientBasisVec K q = _
  rw [inr_smul_ambient, ambientLPARep, lift_ghost]; dsimp [chenGhostOp]
  rw [ambientLiftEnd_basis]; split_ifs <;> rfl
@[simp] theorem realPath_inr_smul_chenBasisElem [DecidableEq V] (p q : InfinitePath V)
    (hq : p.TailEquiv q) {a b : V} (μ : Path a b) :
    (realPath (k := K) μ : LPAUnitization K V) • chenBasisElem K p q hq =
      if h : b = q.head then chenBasisElem K p (q.prependPath (μ.cast rfl h))
        (hq.trans (q.tailEquiv_prependPath (μ.cast rfl h)).symm) else 0 := by
  induction μ generalizing q with
  | nil =>
    rw [realPath_nil, vertex_inr_smul_chenBasisElem]; by_cases ha : a = q.head
    · rw [ite_eq_left ha, dite_eq_left ha]
      exact chenBasisElem_congr K (q.prependPath_of_length_zero _ (Path.length_cast _ _ _)).symm
    · rw [ite_eq_right ha, dite_eq_right ha]
  | @cons x y μ' e ih =>
    rw [realPath_cons, Unitization.inr_mul, mul_smul, arrow_inr_smul_chenBasisElem]
    by_cases hy : y = q.head
    · rw [dite_eq_left hy, dite_eq_left hy, ih, dite_eq_left (q.head_cons (e.cast rfl hy)).symm]
      exact chenBasisElem_congr K
        (by cases hy.trans q.head_def; simp [InfinitePath.prependPath_cons])
    · rw [dite_eq_right hy, dite_eq_right hy, smul_zero]
@[simp] theorem ghostPath_prefixPath_inr_smul_chenBasisElem (p q : InfinitePath V)
    (hq : p.TailEquiv q) (m : ℕ) :
    (ghostPath (k := K) (q.prefixPath m) : LPAUnitization K V) • chenBasisElem K p q hq =
      chenBasisElem K p (q.drop m) (hq.trans (q.tailEquiv_drop m)) := by
  classical
  induction m with
  | zero => rw [InfinitePath.prefixPath_zero, ghostPath_nil, vertex_inr_smul_chenBasisElem,
      ite_eq_left q.head_def.symm]; rfl
  | succ m ih =>
    rw [InfinitePath.prefixPath_succ, ghostPath_cons, Unitization.inr_mul, mul_smul, ih,
      ghost_inr_smul_chenBasisElem, ite_eq_left (Quiver.Total.ext (q.drop_vertex_zero m)
        (by simp [Nat.add_comm]) ((q.drop_arrow_heq m 0).trans (by rw [Nat.zero_add])))]
    exact chenBasisElem_congr K (q.drop_add m 1).symm
/-- Acting by `ghostPath μ` on `[q]` yields `0` when `μ` differs from `q.prefixPath m`. -/
theorem ghostPath_inr_smul_chenBasisElem_eq_zero_of_toTotalList_ne (p q : InfinitePath V)
    (hq : p.TailEquiv q) {a b : V} (μ : Path a b) {m : ℕ} (hm : μ.length = m)
    (hne : μ.toTotalList ≠ (q.prefixPath m).toTotalList) :
    (ghostPath (k := K) μ : LPAUnitization K V) • chenBasisElem K p q hq = 0 := by
  classical
  have hrec : chenBasisElem K p q hq = (realPath (k := K) (q.prefixPath m) : LPAUnitization K V) •
      chenBasisElem K p (q.drop m) (hq.trans (q.tailEquiv_drop m)) := by
    rw [realPath_inr_smul_chenBasisElem, dite_eq_left (q.head_drop m).symm]
    exact chenBasisElem_congr K (q.prependPath_prefixPath_drop m).symm
  have h0 : ghostPath (k := K) μ * realPath (q.prefixPath m) = 0 := by
    have hlen : μ.length = (q.prefixPath m).length := hm.trans (q.length_prefixPath m).symm
    have hsame {x y : V} {p₁ : Path a x} {p₂ : Path a y} (r : Path x y) (hr : p₂ = p₁.comp r)
        (hl : p₁.length = p₂.length) : p₁.toTotalList = p₂.toTotalList := by
      have hr0 : r.length = 0 := by
        have h := congrArg Path.length hr; rw [Path.length_comp] at h; omega
      obtain rfl := Path.eq_of_length_zero r hr0; obtain rfl := Path.eq_nil_of_length_zero r hr0
      rw [hr]; simp
    by_cases ha : a = q.vertex 0
    · subst ha; rcases ghostPath_mul_realPath_trichotomy (k := K) μ (q.prefixPath m) with
        ⟨r, hr⟩ | ⟨r, hr⟩ | hzero
      exacts [absurd (hsame r hr hlen) hne, absurd (hsame r hr hlen.symm).symm hne, hzero]
    · exact ghostPath_mul_realPath_of_source_ne ha μ (q.prefixPath m)
  rw [hrec, ← mul_smul, ← Unitization.inr_mul, h0, Unitization.inr_zero, zero_smul]
/-- Over a finite quiver `V`, `(1 : RowFiniteLeavittPathAlgebra K V)` acts as the identity. -/
@[simp] theorem one_inr_smul_chenModule [Finite V] (p : InfinitePath V) (m : ChenModule K p) :
    ((1 : RowFiniteLeavittPathAlgebra K V) : LPAUnitization K V) • m = m := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hv (u : V) (q : InfinitePath V) : ambientLPARep K V (vertex u) (ambientBasisVec K q) =
      if u = q.vertex 0 then ambientBasisVec K q else 0 := by
    rw [ambientLPARep, lift_vertex]; dsimp [chenVertexOp]; exact ambientLiftEnd_basis _ q
  have hend : ambientLPARep K V 1 = 1 := ambientEnd_ext fun q ↦ by
    rw [one_eq_sum_vertex, map_sum, LinearMap.sum_apply, one_apply_eq_self,
      Finset.sum_eq_single (q.vertex 0) (fun u _ huq ↦ by rw [hv, ite_eq_right huq])
        (fun h ↦ False.elim (h (Finset.mem_univ _))), hv, ite_eq_left rfl]
  apply Subtype.ext; change ((1 : RowFiniteLeavittPathAlgebra K V) : LPAUnitization K V) •
      (m.1 : AmbientChenSpace K V) = m.1; rw [inr_smul_ambient, hend, one_apply_eq_self]
end ActionLemmas

section UnitalBridge
variable (K : Type w) [CommRing K] (V : Type u) [Quiver.{v} V] [Finite V] (p : InfinitePath V)
/-- Unital `RowFiniteLeavittPathAlgebra K V`-module structure on `ChenModule K p` (`[Finite V]`). -/
noncomputable instance instModuleLPAChenModule :
    Module (RowFiniteLeavittPathAlgebra K V) (ChenModule K p) where
  smul a m := (a : LPAUnitization K V) • m; one_smul m := one_inr_smul_chenModule p m
  mul_smul a b m := by exact (congrArg (· • m) (Unitization.inr_mul K a b)).trans (mul_smul _ _ m)
  smul_zero a := smul_zero (a : LPAUnitization K V); smul_add a := smul_add (a : LPAUnitization K V)
  add_smul a b m := by exact (congrArg (· • m) (Unitization.inr_add K a b)).trans (add_smul _ _ m)
  zero_smul m := by exact (congrArg (· • m)
    (Unitization.inr_zero (R := K) (A := RowFiniteLeavittPathAlgebra K V))).trans (zero_smul _ m)
/-- Scalar tower between `K` and `RowFiniteLeavittPathAlgebra K V` on `ChenModule K p`. -/
instance instIsScalarTowerKLPAChenModule :
    IsScalarTower K (RowFiniteLeavittPathAlgebra K V) (ChenModule K p) :=
  ⟨fun r a m ↦ by exact (congrArg (· • m) (Unitization.inr_smul K r a)).trans (smul_assoc r _ m)⟩
/-- Commutativity of `RowFiniteLeavittPathAlgebra K V` and `K` actions on `ChenModule K p`. -/
instance instSMulCommClassLPAKChenModule :
    SMulCommClass (RowFiniteLeavittPathAlgebra K V) K (ChenModule K p) :=
  ⟨fun a r m ↦ smul_comm (a : LPAUnitization K V) r m⟩
/-- Commutativity of `K` and `RowFiniteLeavittPathAlgebra K V` actions on `ChenModule K p`. -/
instance instSMulCommClassKLPAChenModule :
    SMulCommClass K (RowFiniteLeavittPathAlgebra K V) (ChenModule K p) := SMulCommClass.symm _ _ _
end UnitalBridge

section UnitalActionLemmas
variable {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V] [Finite V]
/-- Definitional bridge between the unital and unitized algebra actions on `ChenModule K p`. -/
theorem lpa_smul_chenModule_def {p : InfinitePath V} (a : RowFiniteLeavittPathAlgebra K V)
    (m : ChenModule K p) : a • m = (a : LPAUnitization K V) • m := by rfl
@[simp] theorem unitizationToLPA_smul_chenModule {p : InfinitePath V} (x : LPAUnitization K V)
    (m : ChenModule K p) : unitizationToLPA K V x • m = x • m := by
  induction x using Unitization.ind with
  | inl_add_inr r a =>
    rw [map_add, unitizationToLPA_inl, unitizationToLPA_inr, add_smul, add_smul, smul_assoc,
      one_smul, lpa_smul_chenModule_def]; congr 1; exact Subtype.ext (inl_smul_ambient r m.1).symm
@[simp] theorem vertex_smul_chenBasisElem [DecidableEq V] (p q : InfinitePath V)
    (hq : p.TailEquiv q) (u : V) : vertex (k := K) u • chenBasisElem K p q hq =
      if u = q.head then chenBasisElem K p q hq else 0 := vertex_inr_smul_chenBasisElem p q hq u
@[simp] theorem arrow_smul_chenBasisElem [DecidableEq V] (p q : InfinitePath V) (hq : p.TailEquiv q)
    {a b : V} (e : a ⟶ b) : arrow (k := K) e • chenBasisElem K p q hq =
      if h : b = q.head then chenBasisElem K p (q.cons (e.cast rfl h))
        (hq.trans (q.tailEquiv_cons _).symm) else 0 := arrow_inr_smul_chenBasisElem p q hq e
@[simp] theorem ghost_smul_chenBasisElem (p q : InfinitePath V)
    (hq : p.TailEquiv q) {a b : V} (e : a ⟶ b) [DecidableEq (Quiver.Total V)] :
    ghost (k := K) e • chenBasisElem K p q hq =
      if (⟨q.vertex 0, q.vertex 1, q.arrow 0⟩ : Quiver.Total V) = ⟨a, b, e⟩ then
        chenBasisElem K p (q.drop 1) (hq.trans (q.tailEquiv_drop 1)) else 0 :=
  ghost_inr_smul_chenBasisElem p q hq e
@[simp] theorem realPath_smul_chenBasisElem [DecidableEq V] (p q : InfinitePath V)
    (hq : p.TailEquiv q) {a b : V} (μ : Path a b) : realPath (k := K) μ • chenBasisElem K p q hq =
      if h : b = q.head then chenBasisElem K p (q.prependPath (μ.cast rfl h))
        (hq.trans (q.tailEquiv_prependPath (μ.cast rfl h)).symm) else 0 :=
  realPath_inr_smul_chenBasisElem p q hq μ
@[simp] theorem ghostPath_prefixPath_smul_chenBasisElem (p q : InfinitePath V) (hq : p.TailEquiv q)
    (m : ℕ) : ghostPath (k := K) (q.prefixPath m) • chenBasisElem K p q hq =
      chenBasisElem K p (q.drop m) (hq.trans (q.tailEquiv_drop m)) :=
  ghostPath_prefixPath_inr_smul_chenBasisElem p q hq m
end UnitalActionLemmas

/-! ### 2. Simplicity, endomorphism algebra, and isomorphism criteria for $V_{[p]}$ -/

section ChenModuleStructureTheorems
variable (K : Type w) [Field K] {V : Type u} [Quiver.{v} V]
private lemma exists_ghostPath_prefixPath_smul_eq (p : InfinitePath V) (y : ChenModule K p)
    (q₀ : InfinitePath V) (extra : Finset (InfinitePath V)) :
    ∃ m : ℕ, (∀ r ∈ extra, r ≠ q₀ →
        (q₀.prefixPath m).toTotalList ≠ (r.prefixPath m).toTotalList) ∧
      (ghostPath (k := K) (q₀.prefixPath m) : LPAUnitization K V) • y =
        @dite _ (p.TailEquiv q₀) (Classical.propDecidable _)
          (fun hq₀ ↦ (chenModuleBasis K p).repr y ⟨q₀, hq₀⟩ •
            chenBasisElem K p (q₀.drop m) (hq₀.trans (q₀.tailEquiv_drop m))) (fun _ ↦ 0) := by
  classical
  let B := chenModuleBasis K p; let S := extra ∪ (B.repr y).support.image Subtype.val
  let f (q : InfinitePath V) : ℕ :=
    if h : q = q₀ then 0 else (InfinitePath.exists_prefixPath_toTotalList_ne (Ne.symm h)).choose
  let m := S.sup f
  have hsep r (hr : r ∈ S) (hne : r ≠ q₀) :
      (q₀.prefixPath m).toTotalList ≠ (r.prefixPath m).toTotalList := by
    have hf := Finset.le_sup (f := f) hr; dsimp [f] at hf; rw [dite_eq_right hne] at hf
    exact (InfinitePath.exists_prefixPath_toTotalList_ne (Ne.symm hne)).choose_spec m hf
  refine ⟨m, fun r hr ↦ hsep r (Finset.mem_union_left _ hr), ?_⟩
  conv_lhs => rw [← B.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.smul_sum]
  have hkill (j : {q // p.TailEquiv q}) (hj : j ∈ (B.repr y).support) (hne : j.1 ≠ q₀) :
      (ghostPath (k := K) (q₀.prefixPath m) : LPAUnitization K V) • B j = 0 :=
    (chenModuleBasis_apply K p j).symm ▸ ghostPath_inr_smul_chenBasisElem_eq_zero_of_toTotalList_ne
      p j.1 j.2 (q₀.prefixPath m) (q₀.length_prefixPath m)
      (hsep j.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)) hne)
  by_cases hq₀ : p.TailEquiv q₀
  · rw [dite_eq_left hq₀, Finset.sum_eq_single ⟨q₀, hq₀⟩
      (fun j hj hjne ↦ by rw [smul_comm, hkill j hj fun h ↦ hjne (Subtype.ext h), smul_zero])
      (fun hmem ↦ by rw [Finsupp.notMem_support_iff.mp hmem, zero_smul, smul_zero]),
      smul_comm, chenModuleBasis_apply, ghostPath_prefixPath_inr_smul_chenBasisElem]
  · rw [dite_eq_right hq₀]; exact Finset.sum_eq_zero fun j hj ↦ by
      rw [smul_comm, hkill j hj fun h ↦ hq₀ (h ▸ j.2), smul_zero]
/-- Over a field `K` and arbitrary quiver `V`, every Chen module $V_{[p]}$ is a simple left
`LPAUnitization K V`-module. -/
theorem isSimpleModule_chenModule (p : InfinitePath V) :
    IsSimpleModule (LPAUnitization K V) (ChenModule K p) := by
  classical
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨⟨⟨chenGen K p, 0, chenGen_ne_zero K p⟩⟩, fun y hy z ↦ ?_⟩
  let B := chenModuleBasis K p; let M := Submodule.span (LPAUnitization K V) {y}
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr
    (fun h0 ↦ hy (B.repr.injective (h0.trans (map_zero B.repr).symm)))
  obtain ⟨m, -, hm⟩ := exists_ghostPath_prefixPath_smul_eq K p y i₀.1 ∅
  rw [dite_eq_left i₀.2] at hm
  have hdrop : chenBasisElem K p (i₀.1.drop m) (i₀.2.trans (i₀.1.tailEquiv_drop m)) ∈ M := by
    have h1 := M.smul_mem (ghostPath (k := K) (i₀.1.prefixPath m) : LPAUnitization K V)
      (Submodule.subset_span (Set.mem_singleton y)); rw [hm] at h1
    have h2 := M.smul_mem (algebraMap K (LPAUnitization K V) (B.repr y i₀)⁻¹) h1
    rwa [algebraMap_smul, inv_smul_smul₀ (Finsupp.mem_support_iff.mp hi₀)] at h2
  have hbasis (j : {q // p.TailEquiv q}) : B j ∈ M := by
    obtain ⟨l, k, hlk⟩ := (i₀.2.trans (i₀.1.tailEquiv_drop m)).symm.trans j.2
    have h1 := M.smul_mem
      (ghostPath (k := K) ((i₀.1.drop m).prefixPath l) : LPAUnitization K V) hdrop
    rw [ghostPath_prefixPath_inr_smul_chenBasisElem,
      chenBasisElem_congr K (h₂ := j.2.trans (j.1.tailEquiv_drop k)) hlk] at h1
    have h2 := M.smul_mem (realPath (k := K) (j.1.prefixPath k) : LPAUnitization K V) h1
    rwa [realPath_inr_smul_chenBasisElem, dite_eq_left (j.1.head_drop k).symm,
      chenBasisElem_congr K (h₂ := j.2) (j.1.prependPath_prefixPath_drop k),
      ← chenModuleBasis_apply K p j] at h2
  have hzM : z ∈ M := by
    rw [← B.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
    exact M.sum_mem fun j _ ↦ by
      rw [← algebraMap_smul (LPAUnitization K V) (B.repr z j) (B j)]; exact M.smul_mem _ (hbasis j)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hzM
  exact ⟨a, ha⟩
/-- Over a field `K` and finite quiver `V`, every Chen module $V_{[p]}$ is a simple left
`RowFiniteLeavittPathAlgebra K V`-module. -/
theorem isSimpleModule_chenModule_unital [Finite V] (p : InfinitePath V) :
    IsSimpleModule (RowFiniteLeavittPathAlgebra K V) (ChenModule K p) := by
  have hs := isSimpleModule_chenModule K p
  rw [isSimpleModule_iff_toSpanSingleton_surjective] at hs ⊢
  refine ⟨hs.1, fun y hy z ↦ ?_⟩; obtain ⟨x, rfl⟩ := hs.2 y hy z
  exact ⟨unitizationToLPA K V x, unitizationToLPA_smul_chenModule x y⟩
/-- Repaired endomorphism algebra isomorphism $\mathrm{End}_{L_K(V)}(V_{[p]}) \cong_K K$ over an
arbitrary field `K` and quiver `V` (correcting `main.tex` line 377; see
`README.md#formalization-notes`). -/
noncomputable def chenModuleEndAlgEquiv (p : InfinitePath V) :
    Module.End (LPAUnitization K V) (ChenModule K p) ≃ₐ[K] K := by
  classical
  have : IsSimpleModule (LPAUnitization K V) (ChenModule K p) := isSimpleModule_chenModule K p
  refine (AlgEquiv.ofBijective (Algebra.ofId K (Module.End (LPAUnitization K V) (ChenModule K p)))
    ⟨RingHom.injective _, fun φ ↦ ?_⟩).symm
  let B := chenModuleBasis K p; let pIdx : {q // p.TailEquiv q} := ⟨p, .refl p⟩
  have hsupp (j : {q // p.TailEquiv q}) (hjp : j.1 ≠ p) : B.repr (φ (chenGen K p)) j = 0 := by
    by_contra hcj
    obtain ⟨m, hsep, hm⟩ := exists_ghostPath_prefixPath_smul_eq K p (φ (chenGen K p)) j.1 {p}
    rw [dite_eq_left j.2] at hm
    have h0 : (ghostPath (k := K) (j.1.prefixPath m) : LPAUnitization K V) • φ (chenGen K p) = 0 :=
      by rw [← map_smul φ, chenGen_def, ghostPath_inr_smul_chenBasisElem_eq_zero_of_toTotalList_ne
          p p _ (j.1.prefixPath m) (j.1.length_prefixPath m)
          (hsep p (Finset.mem_singleton_self p) hjp.symm), map_zero]
    rw [hm, smul_eq_zero] at h0; exact chenBasisElem_ne_zero K p _ _ (h0.resolve_left hcj)
  have hy_eq : φ (chenGen K p) = B.repr (φ (chenGen K p)) pIdx • chenGen K p := by
    conv_lhs => rw [← B.linearCombination_repr (φ (chenGen K p)), Finsupp.linearCombination_apply]
    rw [Finsupp.sum, Finset.sum_eq_single pIdx
      (fun j _ hjp ↦ by rw [hsupp j (fun h ↦ hjp (Subtype.ext h)), zero_smul])
      (fun hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, zero_smul]), chenModuleBasis_apply]; rfl
  refine ⟨B.repr (φ (chenGen K p)) pIdx, LinearMap.ext fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ :=
    IsSimpleModule.toSpanSingleton_surjective (LPAUnitization K V) (chenGen_ne_zero K p) z
  change (algebraMap K (Module.End (LPAUnitization K V) (ChenModule K p)) _) (x • chenGen K p) =
    φ (x • chenGen K p)
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
  conv_rhs => rw [map_smul, hy_eq]
  rw [smul_comm]
private noncomputable def chenLinearMapUnitalEquiv [Finite V] (p q : InfinitePath V) :
    (ChenModule K p →ₗ[RowFiniteLeavittPathAlgebra K V] ChenModule K q) ≃ₗ[K]
      (ChenModule K p →ₗ[LPAUnitization K V] ChenModule K q) where
  toFun φ := { toFun := φ, map_add' := map_add φ, map_smul' := fun x m ↦ (by
    rw [RingHom.id_apply, ← unitizationToLPA_smul_chenModule x m, map_smul,
      unitizationToLPA_smul_chenModule]) }
  invFun ψ := { toFun := ψ, map_add' := map_add ψ, map_smul' := fun a m ↦ (by
    rw [RingHom.id_apply, lpa_smul_chenModule_def, lpa_smul_chenModule_def]
    exact ψ.map_smul (a : LPAUnitization K V) m) }
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Unital endomorphism algebra isomorphism $\mathrm{End}_{L_K(V)}(V_{[p]}) \cong_K K$ over a field
`K` and finite quiver `V`. -/
noncomputable def chenModuleUnitalEndAlgEquiv [Finite V] (p : InfinitePath V) :
    Module.End (RowFiniteLeavittPathAlgebra K V) (ChenModule K p) ≃ₐ[K] K :=
  (AlgEquiv.ofLinearEquiv (chenLinearMapUnitalEquiv K p p) rfl (fun _ _ ↦ rfl)).trans
    (chenModuleEndAlgEquiv K p)
/-- Counterexample refuting the literal printed typo `$\mathrm{End}_K(V_{[p]}) \cong K$` of
`main.tex` line 377 on `WeightedRoseQuiver 2` (see `README.md#formalization-notes`). -/
theorem isEmpty_chenModule_linearEnd_ringEquiv_weightedRoseTwo
    (p : InfinitePath (WeightedRoseQuiver 2)) : IsEmpty (Module.End K (ChenModule K p) ≃+* K) := by
  refine ⟨fun e ↦ ?_⟩
  have hv0 : WeightedRoseQuiver.base = p.vertex 0 := (Unique.eq_default (p.vertex 0)).symm
  let q₁ := p.cons ((petalOne (le_refl 2)).cast rfl hv0)
  let q₂ := p.cons ((petalTwo (le_refl 2)).cast rfl hv0)
  have hq₁₂ : q₁ ≠ q₂ := fun h ↦ petalOne_ne_petalTwo (le_refl 2) <| eq_of_heq <|
    (Hom.cast_heq rfl hv0 (petalOne _)).symm.trans <|
      (heq_of_eq (InfinitePath.cons_arrow_zero ..).symm).trans <| (by rw [h] : q₁.arrow 0 ≍
        q₂.arrow 0).trans <| (heq_of_eq (InfinitePath.cons_arrow_zero ..)).trans
          (Hom.cast_heq rfl hv0 (petalTwo _))
  let i₁ : {q // p.TailEquiv q} := ⟨q₁, (p.tailEquiv_cons _).symm⟩
  let i₂ : {q // p.TailEquiv q} := ⟨q₂, (p.tailEquiv_cons _).symm⟩; let B := chenModuleBasis K p
  let P : Module.End K (ChenModule K p) :=
    (LinearMap.toSpanSingleton K (ChenModule K p) (B i₁)).comp (B.coord i₁)
  have hi₂₁ : i₂ ≠ i₁ := fun h ↦ hq₁₂ (congrArg Subtype.val h).symm
  have hPi₁ : P (B i₁) = B i₁ := by simp [P, LinearMap.toSpanSingleton_apply]
  have hPi₂ : P (B i₂) = 0 := by simp [P, LinearMap.toSpanSingleton_apply, B.coord_apply, hi₂₁]
  have hP_idem : P * (1 - P) = 0 := LinearMap.ext fun x ↦ by
    rw [mul_sub, mul_one, LinearMap.sub_apply, LinearMap.zero_apply, mul_apply_eq_comp]
    simp [P, LinearMap.toSpanSingleton_apply, hPi₁]
  rcases mul_eq_zero.mp (by rw [← map_mul, hP_idem, map_zero] : e P * e (1 - P) = 0) with h | h
  · exact B.ne_zero i₁
      (by rw [← hPi₁, e.injective (h.trans (map_zero e).symm), LinearMap.zero_apply])
  · exact B.ne_zero i₂ (by
      rw [(sub_eq_zero.mp (e.injective (h.trans (map_zero e).symm))).symm] at hPi₂
      exact hPi₂)
/-- Two Chen submodules `chenSubmodule K p` and `chenSubmodule K q` inside `AmbientChenSpace K V`
are equal if and only if `p.TailEquiv q`. -/
theorem chenSubmodule_eq_iff_tailEquiv {p q : InfinitePath V} :
    chenSubmodule K p = chenSubmodule K q ↔ p.TailEquiv q := by
  refine ⟨fun heq ↦ ?_, fun hpq ↦ ?_⟩
  · have hp : ambientBasisVec K p ∈ chenSubmodule K q :=
      heq ▸ (mem_chenSpan_basis (.refl p) : ambientBasisVec K p ∈ chenSubmodule K p)
    exact ((Finsupp.mem_supported K _).mp hp (by simp [ambientToFinsupp, ambientBasisVec])).symm
  · ext x; change x ∈ chenSpanSubmodule (K := K) p ↔ x ∈ chenSpanSubmodule (K := K) q
    rw [chenSpanSubmodule, chenSpanSubmodule, show ({r | p.TailEquiv r} : Set _) =
      {r | q.TailEquiv r} from Set.ext fun _ ↦ ⟨hpq.symm.trans, hpq.trans⟩]
/-- Over a field `K` and arbitrary quiver `V`, `ChenModule K p` and `ChenModule K q` are
isomorphic as left `LPAUnitization K V`-modules if and only if `p.TailEquiv q`. -/
theorem nonempty_chenModule_linearEquiv_iff_tailEquiv {p q : InfinitePath V} :
    Nonempty (ChenModule K p ≃ₗ[LPAUnitization K V] ChenModule K q) ↔ p.TailEquiv q := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hpq ↦
    ⟨LinearEquiv.ofEq _ _ ((chenSubmodule_eq_iff_tailEquiv K).mpr hpq)⟩⟩
  by_contra hnot
  obtain ⟨m, -, hm⟩ := exists_ghostPath_prefixPath_smul_eq K q (φ (chenGen K p)) p ∅
  rw [dite_eq_right (fun (h : q.TailEquiv p) ↦ hnot h.symm), ← map_smul φ, chenGen_def,
    ghostPath_prefixPath_inr_smul_chenBasisElem] at hm
  exact chenBasisElem_ne_zero K p (p.drop m) _ (φ.injective (hm.trans (map_zero φ).symm))
/-- Over a field `K` and finite quiver `V`, `ChenModule K p` and `ChenModule K q` are isomorphic
as left `RowFiniteLeavittPathAlgebra K V`-modules if and only if `p.TailEquiv q`. -/
theorem nonempty_chenModule_unitalLinearEquiv_iff_tailEquiv [Finite V] {p q : InfinitePath V} :
    Nonempty (ChenModule K p ≃ₗ[RowFiniteLeavittPathAlgebra K V] ChenModule K q) ↔
      p.TailEquiv q :=
  (Equiv.nonempty_congr
    ⟨fun φ ↦ ⟨chenLinearMapUnitalEquiv K p q φ.toLinearMap, φ.symm, φ.left_inv, φ.right_inv⟩,
     fun ψ ↦ ⟨(chenLinearMapUnitalEquiv K p q).symm ψ.toLinearMap, ψ.symm, ψ.left_inv, ψ.right_inv⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (nonempty_chenModule_linearEquiv_iff_tailEquiv K)
end ChenModuleStructureTheorems

/-! ### 3. Non-finite-presentation of irrational Chen modules and explicit rose witnesses -/

section IrrationalNonFinitePresentation
variable (K : Type w) [Field K] {V : Type u} [Quiver.{v} V]
private lemma prependPath_injective_of_isIrrational {β : InfinitePath V} (hβ : β.IsIrrational) :
    Function.Injective (fun s : (Σ u : V, Path u (β.vertex 0)) ↦ β.prependPath s.2) := by
  rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ heq
  obtain rfl : u₁ = u₂ := (β.head_prependPath w₁).symm.trans
    ((congrArg InfinitePath.head heq).trans (β.head_prependPath w₂))
  have hnot_lt {a b : Path u₁ (β.vertex 0)} (hab : β.prependPath a = β.prependPath b)
      (hlt : a.length < b.length) : False := by
    let k := b.length - a.length; have hk : 0 < k := Nat.sub_pos_of_lt hlt
    have hd := congrArg (·.drop b.length) hab
    rw [β.drop_length_prependPath b, show b.length = a.length + k by omega, InfinitePath.drop_add,
      β.drop_length_prependPath a] at hd
    refine hβ ⟨β.vertex 0, (β.prefixPath k).cast rfl (InfinitePath.vertex_eq_zero_of_drop_eq hd),
      by simpa [Path.length_cast] using hk, ?_⟩
    rw [← InfinitePath.eq_periodicInfinitePath_of_drop_eq hd hk]
    exact InfinitePath.TailEquiv.refl β
  exact Sigma.ext rfl (InfinitePath.eq_of_prependPath_eq_of_length_eq heq
    (le_antisymm (Nat.not_lt.mp (hnot_lt heq.symm)) (Nat.not_lt.mp (hnot_lt heq)))).2
private noncomputable def boundedGhostSpan (D : ℕ) :
    Submodule K (RowFiniteLeavittPathAlgebra K V) := Submodule.span K
  {x | ∃ (u v w : V) (μ : Path u w) (ν : Path v w), ν.length ≤ D ∧ x = realPath μ * ghostPath ν}
private lemma boundedGhostSpan_mono {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    boundedGhostSpan K (V := V) D₁ ≤ boundedGhostSpan K (V := V) D₂ :=
  Submodule.span_mono fun _ ⟨u, v, w, μ, ν, hν, hx⟩ ↦ ⟨u, v, w, μ, ν, le_trans hν h, hx⟩
private lemma exists_finset_subset_boundedGhostSpan (S : Finset (RowFiniteLeavittPathAlgebra K V)) :
    ∃ D : ℕ, ∀ g ∈ S, g ∈ boundedGhostSpan K D := by
  classical
  have hex (x : RowFiniteLeavittPathAlgebra K V) : ∃ D : ℕ, x ∈ boundedGhostSpan K D := by
    have hx : x ∈ Submodule.span K (realGhostMonomialSet K V) := by
      rw [span_realGhostMonomialSet_eq_top]; trivial
    exact Submodule.span_induction (fun _ ⟨u, v, w, μ, ν, hmul⟩ ↦
      ⟨ν.length, Submodule.subset_span ⟨u, v, w, μ, ν, le_rfl, hmul⟩⟩) ⟨0, Submodule.zero_mem _⟩
      (fun _ _ _ _ ⟨D₁, h₁⟩ ⟨D₂, h₂⟩ ↦ ⟨max D₁ D₂, Submodule.add_mem _
        (boundedGhostSpan_mono K (le_max_left _ _) h₁)
        (boundedGhostSpan_mono K (le_max_right _ _) h₂)⟩)
      (fun c _ _ ⟨D, hD⟩ ↦ ⟨D, Submodule.smul_mem _ c hD⟩) hx
  exact ⟨S.sup (fun x ↦ (hex x).choose), fun g hg ↦
    boundedGhostSpan_mono K (Finset.le_sup (f := fun x ↦ (hex x).choose) hg) (hex g).choose_spec⟩
private noncomputable def targetRealSpan (z : V) : Submodule K (RowFiniteLeavittPathAlgebra K V) :=
  Submodule.span K (Set.range fun s : (Σ u : V, Path u z) ↦ realPath (k := K) s.2)
private lemma mul_realPath_prefixPath_mem_targetRealSpan (α : InfinitePath V) (d : ℕ)
    {g : RowFiniteLeavittPathAlgebra K V} (hg : g ∈ boundedGhostSpan K d) :
    g * realPath (k := K) (α.prefixPath d) ∈ targetRealSpan K ((α.drop d).vertex 0) := by
  refine Submodule.span_induction (fun x ⟨u, v, w, μ, ν, hν, hx⟩ ↦ ?_)
    (by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih) hg
  rw [hx, mul_assoc]; by_cases hv : v = α.vertex 0
  · subst hv; rcases ghostPath_mul_realPath_trichotomy (k := K) ν (α.prefixPath d) with
      ⟨r, hr⟩ | ⟨r, hr⟩ | h0
    · rw [hr, ghostPath_mul_realPath_comp, ← realPath_comp,
        ← realPath_cast rfl (α.drop_vertex_zero d).symm (μ.comp r)]
      exact Submodule.subset_span ⟨⟨u, (μ.comp r).cast rfl (α.drop_vertex_zero d).symm⟩, rfl⟩
    · have hr0 : r.length = 0 := by
        have := congrArg Path.length hr; rw [Path.length_comp, α.length_prefixPath] at this; omega
      obtain rfl := Path.eq_of_length_zero r hr0; obtain rfl := Path.eq_nil_of_length_zero r hr0
      rw [Path.comp_nil] at hr; rw [hr, ghostPath_mul_realPath_self, realPath_mul_vertex,
        ← realPath_cast rfl (α.drop_vertex_zero d).symm μ]
      exact Submodule.subset_span ⟨⟨u, μ.cast rfl (α.drop_vertex_zero d).symm⟩, rfl⟩
    · rw [h0, mul_zero]; exact Submodule.zero_mem _
  · rw [ghostPath_mul_realPath_of_source_ne hv, mul_zero]; exact Submodule.zero_mem _
private lemma eq_zero_of_mem_targetRealSpan_of_smul_eq_zero [Finite V] {α β : InfinitePath V}
    (hαβ : α.TailEquiv β) (hβ : β.IsIrrational) {x : RowFiniteLeavittPathAlgebra K V}
    (hx : x ∈ targetRealSpan K (β.vertex 0)) (hsmul : x • chenBasisElem K α β hαβ = 0) : x = 0 := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let φ : (Σ u : V, Path u (β.vertex 0)) → {q // α.TailEquiv q} :=
    fun s ↦ ⟨β.prependPath s.2, hαβ.trans (β.tailEquiv_prependPath s.2).symm⟩
  let B := chenModuleBasis K α
  have hlin : LinearIndependent K (B ∘ φ) := B.linearIndependent.comp φ fun _ _ h ↦
    prependPath_injective_of_isIrrational hβ (congrArg Subtype.val h)
  let act : RowFiniteLeavittPathAlgebra K V →ₗ[K] ChenModule K α :=
    { toFun := (· • chenBasisElem K α β hαβ),
      map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ _, map_smul' := fun a r ↦ smul_assoc a r _ }
  have hact : act (Finsupp.linearCombination K (fun s : Σ u : V, Path u (β.vertex 0) ↦
      realPath (k := K) s.2) c) = Finsupp.linearCombination K (B ∘ φ) c := by
    rw [LinearMap.map_finsupp_linearCombination]
    refine congrArg (Finsupp.linearCombination K · c) (funext fun s ↦ ?_)
    change realPath (k := K) s.2 • chenBasisElem K α β hαβ = B (φ s)
    rw [realPath_smul_chenBasisElem, dite_eq_left β.head_def.symm, chenModuleBasis_apply]; rfl
  change act (Finsupp.linearCombination K _ c) = 0 at hsmul
  have hc0 : c = 0 := linearIndependent_iff.mp hlin c (hact.symm.trans hsmul); simp [hc0]
private lemma exists_branching_step_of_isIrrational [Finite V] {α : InfinitePath V}
    (hα : α.IsIrrational) (D : ℕ) : ∃ (d : ℕ) (u' : V) (b : α.vertex d ⟶ u'),
      D ≤ d ∧ (⟨u', b⟩ : Quiver.Star (α.vertex d)) ≠ ⟨α.vertex (d + 1), α.arrow d⟩ := by
  by_contra hno; push Not at hno
  have hsub (d : ℕ) (hd : D ≤ d) : Subsingleton (Quiver.Star (α.vertex d)) :=
    ⟨fun ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ ↦ (hno d u₁ b₁ hd).trans (hno d u₂ b₂ hd).symm⟩
  obtain ⟨i₁, i₂, hne, hv_eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ ↦ α.vertex (D + i))
  obtain ⟨d₁, p, hd₁, hp, hv0⟩ : ∃ d₁ p, D ≤ d₁ ∧ 0 < p ∧ α.vertex (p + d₁) = α.vertex d₁ := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨D + i₁, i₂ - i₁, by omega, by omega,
        by rw [show i₂ - i₁ + (D + i₁) = D + i₂ by omega, hv_eq]⟩
    · exact ⟨D + i₂, i₁ - i₂, by omega, by omega,
        by rw [show i₁ - i₂ + (D + i₂) = D + i₁ by omega, hv_eq]⟩
  let β := α.drop d₁
  have hsub' (k : ℕ) : Subsingleton (Quiver.Star (β.vertex k)) :=
    (α.drop_vertex d₁ k).symm ▸ hsub (k + d₁) (by omega)
  have hv_all : ∀ k, β.vertex (k + p) = β.vertex k := fun k ↦ by
    induction k with
    | zero => simpa [β] using hv0
    | succ k ih => rw [Nat.succ_add]; exact (Sigma.mk.inj ((hsub' k).elim
        ⟨_, (β.arrow (k + p)).cast ih rfl⟩ ⟨_, β.arrow k⟩)).1
  have hdrop_eq : β.drop p = β :=
    InfinitePath.ext_of_heq (fun k ↦ (β.drop_vertex p k).trans (hv_all k)) fun k ↦
      (β.drop_arrow_heq p k).trans <| (Hom.cast_heq (hv_all k) rfl _).symm.trans <|
        (Sigma.mk.inj ((hsub' k).elim ⟨_, (β.arrow (k + p)).cast (hv_all k) rfl⟩ ⟨_, β.arrow k⟩)).2
  refine ((α.tailEquiv_drop d₁).isIrrational_iff.mp hα) ⟨β.vertex 0,
    (β.prefixPath p).cast rfl (InfinitePath.vertex_eq_zero_of_drop_eq hdrop_eq),
    by simpa [Path.length_cast] using hp,
    by rw [← InfinitePath.eq_periodicInfinitePath_of_drop_eq hdrop_eq hp]; exact .refl β⟩
/-- Over a field `K` and a finite quiver `V`, the Chen module `ChenModule K α` associated to an
irrational infinite ray `α` is never finitely presented as a left
`RowFiniteLeavittPathAlgebra K V`-module. -/
theorem not_finitePresentation_chenModule_of_isIrrational [Finite V] {α : InfinitePath V}
    (hα : α.IsIrrational) :
    ¬ Module.FinitePresentation (RowFiniteLeavittPathAlgebra K V) (ChenModule K α) := by
  classical
  intro hfp; let R := RowFiniteLeavittPathAlgebra K V
  have : IsSimpleModule R (ChenModule K α) := isSimpleModule_chenModule_unital K α
  let π : R →ₗ[R] ChenModule K α := LinearMap.toSpanSingleton R (ChenModule K α) (chenGen K α)
  obtain ⟨S, hS⟩ := Module.FinitePresentation.fg_ker π
    (IsSimpleModule.toSpanSingleton_surjective R (chenGen_ne_zero K α))
  obtain ⟨D, hD⟩ := exists_finset_subset_boundedGhostSpan K S
  have hker_ann (z : R) (hz : z ∈ LinearMap.ker π) (d : ℕ) (hd : D ≤ d) :
      z * realPath (k := K) (α.prefixPath d) = 0 := by
    rw [← hS] at hz
    refine Submodule.span_induction (fun g hgS ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, h₁, h₂, add_zero])
      (fun r _ _ ih ↦ by change (r * _) * _ = 0; rw [mul_assoc, ih, mul_zero]) hz
    have hgen : chenGen K α = realPath (k := K) (α.prefixPath d) •
        chenBasisElem K α (α.drop d) (α.tailEquiv_drop d) := by
      rw [realPath_smul_chenBasisElem, dite_eq_left (α.head_drop d).symm, chenGen_def]
      exact chenBasisElem_congr K (α.prependPath_prefixPath_drop d).symm
    have hg0 : (g * realPath (k := K) (α.prefixPath d)) •
        chenBasisElem K α (α.drop d) (α.tailEquiv_drop d) = 0 := by
      rw [mul_smul, ← hgen]; exact LinearMap.mem_ker.mp (hS ▸ Submodule.subset_span hgS)
    exact eq_zero_of_mem_targetRealSpan_of_smul_eq_zero K (α.tailEquiv_drop d)
      ((α.tailEquiv_drop d).isIrrational_iff.mp hα)
      (mul_realPath_prefixPath_mem_targetRealSpan K α d (boundedGhostSpan_mono K hd (hD g hgS))) hg0
  obtain ⟨d, u', b, hd, hb⟩ := exists_branching_step_of_isIrrational hα D
  let z : R := (vertex (k := K) (α.vertex d) - arrow (α.arrow d) * ghost (α.arrow d)) *
    ghostPath (α.prefixPath d)
  have hz_ker : z ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker]; change z • chenGen K α = 0; dsimp [z]
    rw [mul_smul, chenGen_def, ghostPath_prefixPath_smul_chenBasisElem, sub_smul, mul_smul,
      vertex_smul_chenBasisElem, ite_eq_left (α.head_drop d).symm, ghost_smul_chenBasisElem,
      ite_eq_left (Quiver.Total.ext (α.drop_vertex_zero d) (by simp [Nat.add_comm])
        ((α.drop_arrow_heq d 0).trans (by rw [Nat.zero_add]))),
      chenBasisElem_congr K (h₂ := α.tailEquiv_drop (d + 1)) (α.drop_add d 1).symm,
      arrow_smul_chenBasisElem, dite_eq_left (α.head_drop (d + 1)).symm,
      chenBasisElem_congr K (h₂ := (InfinitePath.TailEquiv.refl α).trans (α.tailEquiv_drop d))
        (cons_drop_succ_eq α d), sub_self]
  have hm := congrArg (· * arrow (k := K) b) (hker_ann z hz_ker d hd)
  rw [zero_mul] at hm; dsimp [z] at hm
  rw [mul_assoc _ (ghostPath (α.prefixPath d)) (realPath (α.prefixPath d)),
    ghostPath_mul_realPath_self, sub_mul, vertex_mul_self, mul_assoc (arrow (α.arrow d)),
    ghost_mul_vertex, sub_mul, vertex_mul_arrow, mul_assoc (arrow (α.arrow d)),
    ghost_mul_arrow_of_ne (x := ⟨α.vertex (d + 1), α.arrow d⟩) (y := ⟨u', b⟩) hb.symm,
    mul_zero, sub_zero] at hm
  exact one_ne_zero
    ((smul_realPath_eq_zero_iff (1 : K) b.toPath).mp (by rw [one_smul, realPath_toPath, hm]))
/-- Explicit infinite ray on `WeightedRoseQuiver n` (`n ≥ 2`) traversing `petalOne hn` at square
indices `Nat.sqrt m * Nat.sqrt m = m` and `petalTwo hn` at non-square indices. -/
def roseIrrationalRay {n : ℕ} (hn : 2 ≤ n) : InfinitePath (WeightedRoseQuiver n) where
  vertex _ := WeightedRoseQuiver.base
  arrow m := if Nat.sqrt m * Nat.sqrt m = m then petalOne hn else petalTwo hn
/-- `roseIrrationalRay hn` is an irrational infinite ray on `WeightedRoseQuiver n` (`n ≥ 2`). -/
theorem isIrrational_roseIrrationalRay {n : ℕ} (hn : 2 ≤ n) :
    (roseIrrationalRay hn).IsIrrational := by
  rintro ⟨v, c, hc, m, l, hml⟩; let p := c.length; let γ := roseIrrationalRay hn
  have hpd : (γ.drop m).drop p = γ.drop m := by
    rw [hml, ← InfinitePath.drop_add, Nat.add_comm, InfinitePath.drop_add,
      Path.drop_length_periodicInfinitePath c hc]
  have hper (t : ℕ) : γ.arrow (t + p + m) = γ.arrow (t + m) := by
    have h1 := ((γ.drop m).drop_arrow_heq p t).trans (γ.drop_arrow_heq m (t + p))
    rw [hpd] at h1; exact eq_of_heq (h1.symm.trans (γ.drop_arrow_heq m t))
  let k := m + p + 1; have hge : m ≤ k * k := by have := Nat.le_mul_self k; omega
  have hsh := hper (k * k - m)
  rw [show k * k - m + p + m = k * k + p by omega, Nat.sub_add_cancel hge] at hsh
  have hsq_succ (t : ℕ) : (t + 1) ^ 2 = t * t + 2 * t + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have hlt2 : k * k + p < k.succ ^ 2 := by rw [Nat.succ_eq_add_one, hsq_succ]; omega
  have hsq : Nat.sqrt (k * k + p) = k := le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hlt2))
    (Nat.le_sqrt.mpr (Nat.le_of_lt (Nat.lt_add_of_pos_right hc)))
  have h1 : γ.arrow (k * k) = petalOne hn := by
    dsimp [γ, roseIrrationalRay]; rw [ite_eq_left (by rw [Nat.sqrt_eq k])]
  have h2 : γ.arrow (k * k + p) = petalTwo hn := by
    dsimp [γ, roseIrrationalRay]; rw [ite_eq_right (by rw [hsq]; omega)]
  rw [h2, h1] at hsh; exact petalOne_ne_petalTwo hn hsh.symm
/-- Non-vacuity witness on `WeightedRoseQuiver n` (`n ≥ 2`): the simple Chen module attached to
`roseIrrationalRay hn` is not finitely presented over
`RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)`. -/
theorem not_finitePresentation_chenModule_roseIrrationalRay {n : ℕ} (hn : 2 ≤ n) :
    ¬ Module.FinitePresentation (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
        (ChenModule K (roseIrrationalRay hn)) :=
  not_finitePresentation_chenModule_of_isIrrational K (isIrrational_roseIrrationalRay hn)
end IrrationalNonFinitePresentation

end Papers.arxiv_2103_00698
