module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti and Víctor Dalmau, "Fractional
   Homomorphism, Weisfeiler-Leman Invariance, and the Sherali-Adams Hierarchy for the Constraint
   Satisfaction Problem", lipics-mfcs-2021-27, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.27.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_mfcs_2021_27.FTreeHom
public import Papers.lipics_mfcs_2021_27.FractionalIsoGraph

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.TFAE
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Theorem 2 `(4) → (3)` and Full Equivalence of Fractional Isomorphism

Proves Theorem 2 `(4) → (3)` from Butti and Dalmau (LIPIcs MFCS 2021,
`doi:10.4230/LIPIcs.MFCS.2021.27`): if two finite relational structures have identical homomorphism
counts from every finite `σ`-ftree, then they admit a common equitable partition
(`hasCommonEquitablePartition_of_homCount_ftree`).

Combines this with `FractionalIso`, `FractionalIsoGraph`, and `FTreeHom` to establish the full
Theorem 2 (`theorem_2`) and its graph specialization (`theorem_2_graph`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.lipics_mfcs_2021_27

universe u v w

/-! ### 1. Rooted Ftrees, Gluing Algebra, and Linear Combinations over `ℚ` -/

/-- A rooted finite `σ`-ftree on `Fin size`. -/
private structure RootedFTree (σ : RelSignature.{u}) where
  size : ℕ
  struct : RelStructure σ (Fin size)
  isFTree : IsFTree struct
  root : Fin size

/-- The trivial 1-vertex rooted ftree. -/
private noncomputable def oneFTree (σ : RelSignature.{u}) : RootedFTree σ :=
  let e : PUnit.{1} ≃ Fin 1 := Equiv.ofUnique PUnit.{1} (Fin 1)
  { size := 1
    struct := relStructureMap (singleVertexStructure σ) e
    isFTree := (isFTree_iff_of_relIso (relIsoMap (singleVertexStructure σ) e)).1
      (isFTree_singleVertexStructure σ)
    root := (relIsoMap (singleVertexStructure σ) e).toEquiv PUnit.unit }

private theorem homAt_oneFTree {σ : RelSignature.{u}} {α : Type*}
    (A : RelStructure σ α) (a : α) :
    homAt (oneFTree σ).struct (oneFTree σ).root A a = 1 := by
  let e : PUnit.{1} ≃ Fin 1 := Equiv.ofUnique PUnit.{1} (Fin 1)
  exact (homAt_eq_of_relIso (relIsoMap (singleVertexStructure σ) e) PUnit.unit A a).symm.trans
    (homAt_singleVertexStructure A a)

/-- Gluing two rooted ftrees at their roots multiplies rooted homomorphism counts pointwise. -/
private noncomputable def mulFTree {σ : RelSignature.{u}}
    (τ₁ τ₂ : RootedFTree σ) : RootedFTree σ := by
  classical
  let G := glueAt τ₁.struct τ₁.root τ₂.struct τ₂.root
  let e := Fintype.equivFin (Fin τ₁.size ⊕ {y : Fin τ₂.size // y ≠ τ₂.root})
  exact
    { size := Fintype.card (Fin τ₁.size ⊕ {y : Fin τ₂.size // y ≠ τ₂.root})
      struct := relStructureMap G e
      isFTree := (isFTree_iff_of_relIso (relIsoMap G e)).1
        (isFTree_glueAt τ₁.isFTree τ₁.root τ₂.isFTree τ₂.root)
      root := (relIsoMap G e).toEquiv (.inl τ₁.root) }

private theorem homAt_mulFTree {σ : RelSignature.{u}}
    (τ₁ τ₂ : RootedFTree σ) {α : Type*} (A : RelStructure σ α) (a : α) :
    homAt (mulFTree τ₁ τ₂).struct (mulFTree τ₁ τ₂).root A a =
      homAt τ₁.struct τ₁.root A a * homAt τ₂.struct τ₂.root A a := by
  classical
  let G := glueAt τ₁.struct τ₁.root τ₂.struct τ₂.root
  let e := Fintype.equivFin (Fin τ₁.size ⊕ {y : Fin τ₂.size // y ≠ τ₂.root})
  exact (homAt_eq_of_relIso (relIsoMap G e) (.inl τ₁.root) A a).symm.trans
    (homAt_glueAt τ₁.struct τ₁.root τ₂.struct τ₂.root A a)

/-- Finite `ℚ`-linear combination of rooted `σ`-ftrees. -/
private structure FTreeComb (σ : RelSignature.{u}) where
  len : ℕ
  coeff : Fin len → ℚ
  tree : Fin len → RootedFTree σ

private noncomputable def evalComb {σ : RelSignature.{u}} (C : FTreeComb σ)
    {α : Type*} (A : RelStructure σ α) (a : α) : ℚ :=
  ∑ idx : Fin C.len, C.coeff idx * (homAt (C.tree idx).struct (C.tree idx).root A a : ℚ)

private noncomputable def constComb (σ : RelSignature.{u}) (c : ℚ) : FTreeComb σ where
  len := 1
  coeff _ := c
  tree _ := oneFTree σ

private theorem evalComb_constComb {σ : RelSignature.{u}} (c : ℚ)
    {α : Type*} (A : RelStructure σ α) (a : α) :
    evalComb (constComb σ c) A a = c := by
  dsimp only [evalComb, constComb]; simp [homAt_oneFTree]

private noncomputable def singleComb {σ : RelSignature.{u}} (τ : RootedFTree σ) : FTreeComb σ where
  len := 1
  coeff _ := 1
  tree _ := τ

private theorem evalComb_singleComb {σ : RelSignature.{u}} (τ : RootedFTree σ)
    {α : Type*} (A : RelStructure σ α) (a : α) :
    evalComb (singleComb τ) A a = (homAt τ.struct τ.root A a : ℚ) := by
  dsimp only [evalComb, singleComb]; simp

private noncomputable def scaleComb {σ : RelSignature.{u}}
    (c : ℚ) (C : FTreeComb σ) : FTreeComb σ where
  len := C.len
  coeff idx := c * C.coeff idx
  tree := C.tree

private theorem evalComb_scaleComb {σ : RelSignature.{u}} (c : ℚ) (C : FTreeComb σ)
    {α : Type*} (A : RelStructure σ α) (a : α) :
    evalComb (scaleComb c C) A a = c * evalComb C A a := by
  dsimp only [evalComb, scaleComb]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def addComb {σ : RelSignature.{u}}
    (C₁ C₂ : FTreeComb σ) : FTreeComb σ where
  len := C₁.len + C₂.len
  coeff idx := Sum.elim C₁.coeff C₂.coeff (finSumFinEquiv.symm idx)
  tree idx := Sum.elim C₁.tree C₂.tree (finSumFinEquiv.symm idx)

private theorem evalComb_addComb {σ : RelSignature.{u}} (C₁ C₂ : FTreeComb σ)
    {α : Type*} (A : RelStructure σ α) (a : α) :
    evalComb (addComb C₁ C₂) A a = evalComb C₁ A a + evalComb C₂ A a := by
  dsimp only [evalComb, addComb]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finSumFinEquiv.symm_apply_apply]; rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [finSumFinEquiv.symm_apply_apply]; rfl

private noncomputable def mulComb {σ : RelSignature.{u}}
    (C₁ C₂ : FTreeComb σ) : FTreeComb σ where
  len := C₁.len * C₂.len
  coeff idx :=
    let p := finProdFinEquiv.symm idx
    C₁.coeff p.1 * C₂.coeff p.2
  tree idx :=
    let p := finProdFinEquiv.symm idx
    mulFTree (C₁.tree p.1) (C₂.tree p.2)

private theorem evalComb_mulComb {σ : RelSignature.{u}} (C₁ C₂ : FTreeComb σ)
    {α : Type*} (A : RelStructure σ α) (a : α) :
    evalComb (mulComb C₁ C₂) A a = evalComb C₁ A a * evalComb C₂ A a := by
  dsimp only [evalComb, mulComb]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [finProdFinEquiv.symm_apply_apply]
  dsimp only
  rw [homAt_mulFTree, Nat.cast_mul]
  ring

private noncomputable def prodListComb {σ : RelSignature.{u}} :
    List (FTreeComb σ) → FTreeComb σ
  | [] => constComb σ 1
  | C :: Cs => mulComb C (prodListComb Cs)

private theorem evalComb_prodListComb {σ : RelSignature.{u}} (L : List (FTreeComb σ))
    {α : Type*} (A : RelStructure σ α) (a : α) :
    evalComb (prodListComb L) A a = (L.map fun C ↦ evalComb C A a).prod := by
  induction L with
  | nil => simp [prodListComb, evalComb_constComb]
  | cons C Cs ih => simp [prodListComb, evalComb_mulComb, ih]

/-! ### 2. Attaching Rooted Ftrees to Every Vertex of a Base Ftree -/

/-- Result of attaching rooted ftrees to vertices of a base ftree `T₀`. -/
private structure AttachedFTree {σ : RelSignature.{u}} {γ : Type} (T₀ : RelStructure σ γ) where
  carrier : Type
  fintype : Fintype carrier
  struct : RelStructure σ carrier
  isFTree : IsFTree struct
  emb : RelHom T₀ struct

/-- Recursively glue rooted ftrees `τ v` onto vertices `v ∈ L` of a finite ftree `T₀`. -/
private noncomputable def attachList {σ : RelSignature.{u}} {γ : Type} [Fintype γ]
    (T₀ : RelStructure σ γ) (hT₀ : IsFTree T₀) (τ : γ → RootedFTree σ) :
    List γ → AttachedFTree T₀
  | [] =>
    { carrier := γ
      fintype := inferInstance
      struct := T₀
      isFTree := hT₀
      emb := ⟨id, fun ht ↦ ht⟩ }
  | v :: vs =>
    let A' := attachList T₀ hT₀ τ vs
    let TG := glueAt A'.struct (A'.emb v) (τ v).struct (τ v).root
    { carrier := A'.carrier ⊕ {y : Fin (τ v).size // y ≠ (τ v).root}
      fintype := @instFintypeSum _ _ A'.fintype (@Subtype.fintype _ _ (Classical.decPred _) _)
      struct := TG
      isFTree := isFTree_glueAt A'.isFTree (A'.emb v) (τ v).isFTree (τ v).root
      emb := ⟨Sum.inl ∘ A'.emb, fun {R t} ht ↦
        (mem_glueAt_rel_iff A'.struct (A'.emb v) (τ v).struct (τ v).root R _).2
          (.inl ⟨A'.emb ∘ t, A'.emb.map_rel ht, rfl⟩)⟩ }

private theorem attachList_fiber_card {σ : RelSignature.{u}} {γ : Type} [Fintype γ]
    (T₀ : RelStructure σ γ) (hT₀ : IsFTree T₀) (τ : γ → RootedFTree σ) (L : List γ)
    {δ : Type*} (X : RelStructure σ δ) (h₀ : RelHom T₀ X) :
    Nat.card {h : RelHom (attachList T₀ hT₀ τ L).struct X //
        ∀ u : γ, h ((attachList T₀ hT₀ τ L).emb u) = h₀ u} =
      (L.map fun v ↦ homAt (τ v).struct (τ v).root X (h₀ v)).prod := by
  classical
  induction L with
  | nil =>
    change Nat.card {h : RelHom T₀ X // ∀ u : γ, h u = h₀ u} = 1
    have e : {h : RelHom T₀ X // ∀ u : γ, h u = h₀ u} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨h₀, fun _ ↦ rfl⟩
        left_inv := fun ⟨h, hh⟩ ↦ Subtype.ext (by ext u; exact (hh u).symm)
        right_inv := fun ⟨⟩ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]
  | cons v vs ih =>
    let A' := attachList T₀ hT₀ τ vs
    let TG := glueAt A'.struct (A'.emb v) (τ v).struct (τ v).root
    let ι₁ : A'.carrier → A'.carrier ⊕ {y : Fin (τ v).size // y ≠ (τ v).root} := Sum.inl
    let ι₂ : Fin (τ v).size → A'.carrier ⊕ {y : Fin (τ v).size // y ≠ (τ v).root} :=
      fun y ↦ @dite _ (y = (τ v).root) (Classical.dec _)
        (fun _ ↦ Sum.inl (A'.emb v)) (fun h ↦ Sum.inr ⟨y, h⟩)
    have hmem_TG : ∀ R t, t ∈ TG.rel R ↔
        (∃ t₁ ∈ A'.struct.rel R, ι₁ ∘ t₁ = t) ∨ (∃ t₂ ∈ (τ v).struct.rel R, ι₂ ∘ t₂ = t) :=
      fun R t ↦ mem_glueAt_rel_iff A'.struct (A'.emb v) (τ v).struct (τ v).root R t
    have hι₂_root : ι₂ (τ v).root = Sum.inl (A'.emb v) := by
      dsimp only [ι₂]; simp only [dite_true]
    have hι₂_ne : ∀ y : {y : Fin (τ v).size // y ≠ (τ v).root}, ι₂ y.1 = Sum.inr y := fun y ↦ by
      dsimp only [ι₂]; simp only [y.2, dite_false]
    have e : {h : RelHom (attachList T₀ hT₀ τ (v :: vs)).struct X //
          ∀ u : γ, h ((attachList T₀ hT₀ τ (v :: vs)).emb u) = h₀ u} ≃
        {h_v : RelHom (τ v).struct X // h_v (τ v).root = h₀ v} ×
        {h' : RelHom A'.struct X // ∀ u : γ, h' (A'.emb u) = h₀ u} :=
      { toFun := fun ⟨h, hh⟩ ↦
          (⟨⟨h ∘ ι₂, fun {R t} ht ↦ h.map_rel ((hmem_TG R _).2 (.inr ⟨t, ht, rfl⟩))⟩,
            by change h (ι₂ (τ v).root) = h₀ v; rw [hι₂_root]; exact hh v⟩,
           ⟨⟨h ∘ ι₁, fun {R t} ht ↦ h.map_rel ((hmem_TG R _).2 (.inl ⟨t, ht, rfl⟩))⟩, hh⟩)
        invFun := fun (⟨hv, hvr⟩, ⟨h', hh'⟩) ↦
          ⟨⟨Sum.elim h' (fun y ↦ hv y.1), fun {R t} ht ↦ by
              rcases (hmem_TG R t).1 ht with ⟨t₁, ht₁, rfl⟩ | ⟨t₂, ht₂, rfl⟩
              · exact h'.map_rel ht₁
              · have hcomp : (fun i ↦ Sum.elim h' (fun y : {y : Fin (τ v).size // y ≠ (τ v).root} ↦
                    hv y.1) (ι₂ (t₂ i))) = hv ∘ t₂ := funext fun i ↦ by
                  by_cases hti : t₂ i = (τ v).root
                  · simp only [hti, hι₂_root, Sum.elim_inl, hh' v, hvr, Function.comp_apply]
                  · rw [hι₂_ne ⟨t₂ i, hti⟩, Sum.elim_inr]; rfl
                change (fun i ↦ Sum.elim h' (fun y ↦ hv y.1) (ι₂ (t₂ i))) ∈ X.rel R
                rw [hcomp]; exact hv.map_rel ht₂⟩, hh'⟩
        left_inv := fun ⟨h, _⟩ ↦ by
          apply Subtype.ext; ext z
          cases z with
          | inl x => rfl
          | inr y => change h (ι₂ y.1) = h (.inr y); rw [hι₂_ne y]
        right_inv := fun (⟨hv, hvr⟩, ⟨h', hh'⟩) ↦ by
          refine Prod.ext (Subtype.ext (by
            ext y
            change Sum.elim h' (fun y : {y : Fin (τ v).size // y ≠ (τ v).root} ↦ hv y.1)
              (ι₂ y) = hv y
            by_cases hy : y = (τ v).root
            · rw [hy, hι₂_root, Sum.elim_inl, hh' v, hvr]
            · rw [hι₂_ne ⟨y, hy⟩, Sum.elim_inr])) (Subtype.ext (by ext x; rfl)) }
    rw [List.map_cons, List.prod_cons, Nat.card_congr e, Nat.card_prod, ← homAt_eq_card, ih]

/-- Attach a family `τ : Quotient π → RootedFTree σ` to every vertex of `starRelStructure σ R π`. -/
private noncomputable def attachStarFTree {σ : RelSignature.{u}}
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) [DecidableRel π.r]
    (τ : Quotient π → RootedFTree σ) :
    AttachedFTree (starRelStructure σ R π) :=
  attachList (starRelStructure σ R π) (isFTree_starRelStructure σ R π) τ
    (Finset.univ : Finset (Quotient π)).toList

private theorem attachStarFTree_fiber_card {σ : RelSignature.{u}}
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) [DecidableRel π.r]
    (τ : Quotient π → RootedFTree σ)
    {δ : Type*} (X : RelStructure σ δ) (h₀ : RelHom (starRelStructure σ R π) X) :
    Nat.card {h : RelHom (attachStarFTree R π τ).struct X //
        ∀ q : Quotient π, h ((attachStarFTree R π τ).emb q) = h₀ q} =
      ∏ q : Quotient π, homAt (τ q).struct (τ q).root X (h₀ q) := by
  rw [attachStarFTree, attachList_fiber_card]
  exact Finset.prod_map_toList (Finset.univ : Finset (Quotient π))
    (fun q ↦ homAt (τ q).struct (τ q).root X (h₀ q))

private theorem homCount_attachStarFTree {σ : RelSignature.{u}}
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) [DecidableRel π.r]
    (τ : Quotient π → RootedFTree σ)
    {δ : Type*} [Fintype δ] (X : RelStructure σ δ) :
    let Att := attachStarFTree R π τ
    homCount Att.struct X =
      ∑ t ∈ @Finset.filter _
          (fun t : Fin (σ.arity R) → δ ↦ t ∈ X.rel R ∧ ∀ u v, π.r u v → t u = t v)
          (Classical.decPred _) Finset.univ,
        ∏ q : Quotient π, homAt (τ q).struct (τ q).root X (t q.out) := by
  classical
  intro Att
  let T₀ := starRelStructure σ R π
  have hfin_Att : Fintype Att.carrier := Att.fintype
  have hfin_hom0 : Finite (RelHom T₀ X) :=
    Finite.of_injective (fun h : RelHom T₀ X ↦ (h : Quotient π → δ))
      (fun h₁ h₂ heq ↦ by ext q; exact congrFun heq q)
  have hfin_homA : Finite (RelHom Att.struct X) :=
    Finite.of_injective (fun h : RelHom Att.struct X ↦ (h : Att.carrier → δ))
      (fun h₁ h₂ heq ↦ by ext z; exact congrFun heq z)
  cases nonempty_fintype (RelHom T₀ X)
  cases nonempty_fintype (RelHom Att.struct X)
  rw [homCount_eq_card]
  have e : RelHom Att.struct X ≃
      Σ h₀ : RelHom T₀ X, {h : RelHom Att.struct X // ∀ q : Quotient π, h (Att.emb q) = h₀ q} :=
    { toFun := fun h ↦
        ⟨⟨h ∘ Att.emb, fun {R' t'} ht' ↦ h.map_rel (Att.emb.map_rel ht')⟩, ⟨h, fun _ ↦ rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨h₀, ⟨h, hh⟩⟩ ↦ by
        have hcomp : (⟨h ∘ Att.emb, fun {R' t'} ht' ↦ h.map_rel (Att.emb.map_rel ht')⟩ :
            RelHom T₀ X) = h₀ := by ext q; exact hh q
        cases hcomp; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum_hom : ∑ h₀ : RelHom T₀ X,
        Fintype.card {h : RelHom Att.struct X // ∀ q : Quotient π, h (Att.emb q) = h₀ q} =
      ∑ h₀ : RelHom T₀ X, ∏ q : Quotient π, homAt (τ q).struct (τ q).root X (h₀ q) := by
    refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
    rw [← Nat.card_eq_fintype_card]
    exact attachStarFTree_fiber_card R π τ X h₀
  rw [hsum_hom]
  refine Finset.sum_bij
    (fun (h₀ : RelHom T₀ X) _ ↦ fun i : Fin (σ.arity R) ↦ h₀ (Quotient.mk π i))
    ?_ ?_ ?_ ?_
  · intro h₀ _
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨Finset.mem_univ _, h₀.map_rel ((mem_starRelStructure_rel_iff σ R π R _).2 ⟨rfl, rfl⟩),
      fun u v huv ↦ congrArg h₀ (Quotient.sound huv)⟩
  · intro h₁ _ h₂ _ heq
    ext q; refine Quotient.inductionOn q fun i ↦ congrFun heq i
  · intro t ht
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at ht
    let f : Quotient π → δ := Quotient.lift t (fun u v huv ↦ ht.2.2 u v huv)
    have hf_hom : ∀ {R' : σ.Rel} {t' : Fin (σ.arity R') → Quotient π},
        t' ∈ T₀.rel R' → f ∘ t' ∈ X.rel R' := fun {R' t'} ht' ↦ by
      rcases (mem_starRelStructure_rel_iff σ R π R' t').1 ht' with ⟨rfl, rfl⟩; exact ht.2.1
    exact ⟨⟨f, hf_hom⟩, Finset.mem_univ _, rfl⟩
  · intro h₀ _
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    dsimp only; rw [Quotient.out_eq q]

private theorem homAt_attachStarFTree {σ : RelSignature.{u}}
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) [DecidableRel π.r]
    (τ : Quotient π → RootedFTree σ)
    (q₀ : Quotient π) {δ : Type*} [Fintype δ] (X : RelStructure σ δ) (x : δ) :
    let Att := attachStarFTree R π τ
    homAt Att.struct (Att.emb q₀) X x =
      ∑ t ∈ @Finset.filter _
          (fun t : Fin (σ.arity R) → δ ↦
            t ∈ X.rel R ∧ (∀ u v, π.r u v → t u = t v) ∧ t q₀.out = x)
          (Classical.decPred _) Finset.univ,
        ∏ q : Quotient π, homAt (τ q).struct (τ q).root X (t q.out) := by
  classical
  intro Att
  let T₀ := starRelStructure σ R π
  have hfin_Att : Fintype Att.carrier := Att.fintype
  have hfin_hom0 : Finite (RelHom T₀ X) :=
    Finite.of_injective (fun h : RelHom T₀ X ↦ (h : Quotient π → δ))
      (fun h₁ h₂ heq ↦ by ext q; exact congrFun heq q)
  have hfin_homA : Finite (RelHom Att.struct X) :=
    Finite.of_injective (fun h : RelHom Att.struct X ↦ (h : Att.carrier → δ))
      (fun h₁ h₂ heq ↦ by ext z; exact congrFun heq z)
  cases nonempty_fintype (RelHom T₀ X)
  cases nonempty_fintype (RelHom Att.struct X)
  rw [homAt_eq_card]
  have e : {h : RelHom Att.struct X // h (Att.emb q₀) = x} ≃
      Σ h₀ : {h₀ : RelHom T₀ X // h₀ q₀ = x},
        {h : RelHom Att.struct X // ∀ q : Quotient π, h (Att.emb q) = h₀.1 q} :=
    { toFun := fun ⟨h, hx⟩ ↦
        ⟨⟨⟨h ∘ Att.emb, fun {R' t'} ht' ↦ h.map_rel (Att.emb.map_rel ht')⟩, hx⟩, ⟨h, fun _ ↦ rfl⟩⟩
      invFun := fun ⟨⟨h₀, hx⟩, ⟨h, hh⟩⟩ ↦ ⟨h, (hh q₀).trans hx⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨h₀, hx⟩, ⟨h, hh⟩⟩ ↦ by
        have hcomp : (⟨⟨h ∘ Att.emb, fun {R' t'} ht' ↦ h.map_rel (Att.emb.map_rel ht')⟩,
            (hh q₀).trans hx⟩ : {h₀ : RelHom T₀ X // h₀ q₀ = x}) = ⟨h₀, hx⟩ :=
          Subtype.ext (by ext q; exact hh q)
        cases hcomp; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum_hom : ∑ h₀ : {h₀ : RelHom T₀ X // h₀ q₀ = x},
        Fintype.card {h : RelHom Att.struct X // ∀ q : Quotient π, h (Att.emb q) = h₀.1 q} =
      ∑ h₀ : {h₀ : RelHom T₀ X // h₀ q₀ = x},
        ∏ q : Quotient π, homAt (τ q).struct (τ q).root X (h₀.1 q) := by
    refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
    rw [← Nat.card_eq_fintype_card]
    exact attachStarFTree_fiber_card R π τ X h₀.1
  rw [hsum_hom]
  refine Finset.sum_bij
    (fun (h₀ : {h₀ : RelHom T₀ X // h₀ q₀ = x}) _ ↦
      fun i : Fin (σ.arity R) ↦ h₀.1 (Quotient.mk π i))
    ?_ ?_ ?_ ?_
  · intro ⟨h₀, hx⟩ _
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨Finset.mem_univ _, h₀.map_rel ((mem_starRelStructure_rel_iff σ R π R _).2 ⟨rfl, rfl⟩),
      fun u v huv ↦ congrArg h₀ (Quotient.sound huv), ?_⟩
    dsimp only; rw [Quotient.out_eq q₀]; exact hx
  · intro ⟨h₁, _⟩ _ ⟨h₂, _⟩ _ heq
    apply Subtype.ext; ext q; refine Quotient.inductionOn q fun i ↦ congrFun heq i
  · intro t ht
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at ht
    let f : Quotient π → δ := Quotient.lift t (fun u v huv ↦ ht.2.2.1 u v huv)
    have hf_hom : ∀ {R' : σ.Rel} {t' : Fin (σ.arity R') → Quotient π},
        t' ∈ T₀.rel R' → f ∘ t' ∈ X.rel R' := fun {R' t'} ht' ↦ by
      rcases (mem_starRelStructure_rel_iff σ R π R' t').1 ht' with ⟨rfl, rfl⟩; exact ht.2.1
    have hfq₀ : f q₀ = x := by
      have := congrArg f (Quotient.out_eq q₀); rw [← this]; exact ht.2.2.2
    exact ⟨⟨⟨f, hf_hom⟩, hfq₀⟩, Finset.mem_univ _, rfl⟩
  · intro ⟨h₀, _⟩ _
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    dsimp only; rw [Quotient.out_eq q]

/-! ### 3. Partition Lattice Helpers and Counting Lemmas -/

private theorem finite_setoid (ι : Type) [Finite ι] : Finite (Setoid ι) :=
  Finite.of_injective (fun s : Setoid ι ↦ s.r) fun _ _ h ↦ by
    ext u v; exact iff_of_eq (congrFun (congrFun h u) v)

private theorem card_quotient_lt_of_coarser_ne {ι : Type} [Fintype ι]
    {π₁ π₂ : Setoid ι} (hle : ∀ u v, π₁.r u v → π₂.r u v) (hne : π₁ ≠ π₂) :
    @Fintype.card (Quotient π₂) (by classical exact inferInstance) <
      @Fintype.card (Quotient π₁) (by classical exact inferInstance) := by
  classical
  let f : Quotient π₁ → Quotient π₂ := Quotient.map' id hle
  have hsurj : Function.Surjective f := fun q ↦
    Quotient.inductionOn q fun i ↦ ⟨Quotient.mk π₁ i, rfl⟩
  have hle_card := Fintype.card_le_of_surjective f hsurj
  by_contra hge
  have hinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, by omega⟩).1
  apply hne; ext u v
  exact ⟨hle u v, fun h2 ↦ Quotient.exact (hinj (Quotient.sound h2))⟩

private noncomputable def leCnt {σ : RelSignature.{u}} {δ : Type*} [Fintype δ]
    (X : RelStructure σ δ) {m : ℕ} (pX : δ → Fin m)
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) (cls : Quotient π → Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin (σ.arity R) → δ ↦
    t ∈ X.rel R ∧ (∀ u v, π.r u v → t u = t v) ∧ ∀ u, pX (t u) = cls (Quotient.mk π u)).card

private noncomputable def exactCnt {σ : RelSignature.{u}} {δ : Type*} [Fintype δ]
    (X : RelStructure σ δ) {m : ℕ} (pX : δ → Fin m)
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) (cls : Quotient π → Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin (σ.arity R) → δ ↦
    t ∈ X.rel R ∧ (∀ u v, t u = t v ↔ π.r u v) ∧ ∀ u, pX (t u) = cls (Quotient.mk π u)).card

private noncomputable def leCntAt {σ : RelSignature.{u}} {δ : Type*} [Fintype δ]
    (X : RelStructure σ δ) {m : ℕ} (pX : δ → Fin m) (x : δ)
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) (q₀ : Quotient π)
    (cls : Quotient π → Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin (σ.arity R) → δ ↦
    t ∈ X.rel R ∧ (∀ u v, π.r u v → t u = t v) ∧ t q₀.out = x ∧
      ∀ u, pX (t u) = cls (Quotient.mk π u)).card

private noncomputable def exactCntAt {σ : RelSignature.{u}} {δ : Type*} [Fintype δ]
    (X : RelStructure σ δ) {m : ℕ} (pX : δ → Fin m) (x : δ)
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) (q₀ : Quotient π)
    (cls : Quotient π → Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin (σ.arity R) → δ ↦
    t ∈ X.rel R ∧ (∀ u v, t u = t v ↔ π.r u v) ∧ t q₀.out = x ∧
      ∀ u, pX (t u) = cls (Quotient.mk π u)).card

private theorem leCnt_eq_sum_exactCnt {σ : RelSignature.{u}} {δ : Type*} [Fintype δ]
    (X : RelStructure σ δ) {m : ℕ} (pX : δ → Fin m)
    (R : σ.Rel) [Fintype (Setoid (Fin (σ.arity R)))]
    (π : Setoid (Fin (σ.arity R))) (cls : Quotient π → Fin m) :
    leCnt X pX R π cls =
      exactCnt X pX R π cls +
        ∑ π' ∈ @Finset.filter _ (fun π' : Setoid (Fin (σ.arity R)) ↦
            π' ≠ π ∧ (∀ u v, π.r u v → π'.r u v) ∧
              ∀ u v, π'.r u v → cls (Quotient.mk π u) = cls (Quotient.mk π v))
            (Classical.decPred _) Finset.univ,
          exactCnt X pX R π' (fun q ↦ cls (Quotient.mk π q.out)) := by
  classical
  unfold leCnt exactCnt
  let S := Finset.univ.filter fun t : Fin (σ.arity R) → δ ↦
    t ∈ X.rel R ∧ (∀ u v, π.r u v → t u = t v) ∧ ∀ u, pX (t u) = cls (Quotient.mk π u)
  let Coarser := (Finset.univ : Finset (Setoid (Fin (σ.arity R)))).filter fun π' ↦
    (∀ u v, π.r u v → π'.r u v) ∧
      ∀ u v, π'.r u v → cls (Quotient.mk π u) = cls (Quotient.mk π v)
  have hS : S.card = ∑ π' ∈ Coarser, (S.filter fun t ↦ Setoid.ker t = π').card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := Coarser)
      (g := fun t : Fin (σ.arity R) → δ ↦ Setoid.ker t)]
    · refine Finset.sum_congr rfl fun _ _ ↦ by simp
    · intro t ht
      simp only [S, Coarser, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      refine ⟨fun u v huv ↦ ht.2.1 u v huv, fun u v huv ↦ ?_⟩
      rw [← ht.2.2 u, ← ht.2.2 v]; exact congrArg pX huv
  have hmem_π : π ∈ Coarser := by
    simp only [Coarser, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ _ h ↦ h, fun u v h ↦ congrArg cls (Quotient.sound h)⟩
  rw [hS, ← Finset.add_sum_erase Coarser _ hmem_π]
  congr 1
  · congr 1; ext t
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hm, _, hcls⟩, hker⟩ ↦
        ⟨hm, fun u v ↦ iff_of_eq (congrArg (fun s : Setoid _ ↦ s.r u v) hker), hcls⟩,
      fun ⟨hm, hiff, hcls⟩ ↦ ⟨⟨hm, fun u v h ↦ (hiff u v).2 h, hcls⟩, by ext u v; exact hiff u v⟩⟩
  · have herase : Coarser.erase π =
        @Finset.filter _ (fun π' : Setoid (Fin (σ.arity R)) ↦
          π' ≠ π ∧ (∀ u v, π.r u v → π'.r u v) ∧
            ∀ u v, π'.r u v → cls (Quotient.mk π u) = cls (Quotient.mk π v))
          (Classical.decPred _) Finset.univ := by
      ext π'; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      simp only [Coarser, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [herase]
    refine Finset.sum_congr rfl fun π' hπ' ↦ ?_
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hπ'
    have hπ := hπ'.2
    congr 1; ext t
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hm, _, hcls⟩, hker⟩
      refine ⟨hm, fun u v ↦ iff_of_eq (congrArg (fun s : Setoid _ ↦ s.r u v) hker), fun u ↦ ?_⟩
      rw [hcls u]
      exact hπ.2.2 u (Quotient.mk π' u).out
        (Quotient.exact (Quotient.out_eq (Quotient.mk π' u)).symm)
    · rintro ⟨hm, hiff, hcls⟩
      refine ⟨⟨hm, fun u v h ↦ (hiff u v).2 (hπ.2.1 u v h), fun u ↦ ?_⟩, by ext u v; exact hiff u v⟩
      rw [hcls u]
      exact (hπ.2.2 u (Quotient.mk π' u).out
        (Quotient.exact (Quotient.out_eq (Quotient.mk π' u)).symm)).symm

private theorem leCntAt_eq_sum_exactCntAt {σ : RelSignature.{u}} {δ : Type*} [Fintype δ]
    (X : RelStructure σ δ) {m : ℕ} (pX : δ → Fin m) (x : δ)
    (R : σ.Rel) [Fintype (Setoid (Fin (σ.arity R)))]
    (π : Setoid (Fin (σ.arity R))) (q₀ : Quotient π) (cls : Quotient π → Fin m) :
    leCntAt X pX x R π q₀ cls =
      exactCntAt X pX x R π q₀ cls +
        ∑ π' ∈ @Finset.filter _ (fun π' : Setoid (Fin (σ.arity R)) ↦
            π' ≠ π ∧ (∀ u v, π.r u v → π'.r u v) ∧
              ∀ u v, π'.r u v → cls (Quotient.mk π u) = cls (Quotient.mk π v))
            (Classical.decPred _) Finset.univ,
          exactCntAt X pX x R π' (Quotient.mk π' q₀.out) (fun q ↦ cls (Quotient.mk π q.out)) := by
  classical
  unfold leCntAt exactCntAt
  let S := Finset.univ.filter fun t : Fin (σ.arity R) → δ ↦
    t ∈ X.rel R ∧ (∀ u v, π.r u v → t u = t v) ∧ t q₀.out = x ∧
      ∀ u, pX (t u) = cls (Quotient.mk π u)
  let Coarser := (Finset.univ : Finset (Setoid (Fin (σ.arity R)))).filter fun π' ↦
    (∀ u v, π.r u v → π'.r u v) ∧
      ∀ u v, π'.r u v → cls (Quotient.mk π u) = cls (Quotient.mk π v)
  have hS : S.card = ∑ π' ∈ Coarser, (S.filter fun t ↦ Setoid.ker t = π').card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := Coarser)
      (g := fun t : Fin (σ.arity R) → δ ↦ Setoid.ker t)]
    · refine Finset.sum_congr rfl fun _ _ ↦ by simp
    · intro t ht
      simp only [S, Coarser, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      refine ⟨fun u v huv ↦ ht.2.1 u v huv, fun u v huv ↦ ?_⟩
      rw [← ht.2.2.2 u, ← ht.2.2.2 v]; exact congrArg pX huv
  have hmem_π : π ∈ Coarser := by
    simp only [Coarser, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ _ h ↦ h, fun u v h ↦ congrArg cls (Quotient.sound h)⟩
  rw [hS, ← Finset.add_sum_erase Coarser _ hmem_π]
  congr 1
  · congr 1; ext t
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hm, _, hx, hcls⟩, hker⟩ ↦
        ⟨hm, fun u v ↦ iff_of_eq (congrArg (fun s : Setoid _ ↦ s.r u v) hker), hx, hcls⟩,
      fun ⟨hm, hiff, hx, hcls⟩ ↦
        ⟨⟨hm, fun u v h ↦ (hiff u v).2 h, hx, hcls⟩, by ext u v; exact hiff u v⟩⟩
  · have herase : Coarser.erase π =
        @Finset.filter _ (fun π' : Setoid (Fin (σ.arity R)) ↦
          π' ≠ π ∧ (∀ u v, π.r u v → π'.r u v) ∧
            ∀ u v, π'.r u v → cls (Quotient.mk π u) = cls (Quotient.mk π v))
          (Classical.decPred _) Finset.univ := by
      ext π'; rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      simp only [Coarser, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [herase]
    refine Finset.sum_congr rfl fun π' hπ' ↦ ?_
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hπ'
    have hπ := hπ'.2
    congr 1; ext t
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hm, _, hx, hcls⟩, hker⟩
      have hiff : ∀ u v, t u = t v ↔ π'.r u v :=
        fun u v ↦ iff_of_eq (congrArg (fun s : Setoid _ ↦ s.r u v) hker)
      have hqout : t (Quotient.mk π' q₀.out).out = x := by
        rw [← hx]; exact (hiff _ _).2 (Quotient.exact (Quotient.out_eq (Quotient.mk π' q₀.out)))
      refine ⟨hm, hiff, hqout, fun u ↦ ?_⟩
      rw [hcls u]
      exact hπ.2.2 u (Quotient.mk π' u).out
        (Quotient.exact (Quotient.out_eq (Quotient.mk π' u)).symm)
    · rintro ⟨hm, hiff, hx, hcls⟩
      have hqout : t q₀.out = x := by
        rw [← hx]
        exact (hiff _ _).2 (Quotient.exact (Quotient.out_eq (Quotient.mk π' q₀.out)).symm)
      refine ⟨⟨hm, fun u v h ↦ (hiff u v).2 (hπ.2.1 u v h), hqout, fun u ↦ ?_⟩,
        by ext u v; exact hiff u v⟩
      rw [hcls u]
      exact (hπ.2.2 u (Quotient.mk π' u).out
        (Quotient.exact (Quotient.out_eq (Quotient.mk π' u)).symm)).symm

private theorem leCnt_eq_sum_attachStar {σ : RelSignature.{u}}
    {δ : Type*} [Fintype δ] (X : RelStructure σ δ) {m : ℕ} (pX : δ → Fin m)
    (ind : Fin m → FTreeComb σ)
    (hindX : ∀ i x, evalComb (ind i) X x = if pX x = i then 1 else 0)
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) [DecidableRel π.r]
    (cls : Quotient π → Fin m) :
    let C : Quotient π → FTreeComb σ := fun q ↦ ind (cls q)
    (leCnt X pX R π cls : ℚ) =
      ∑ f : (q : Quotient π) → Fin (C q).len,
        (∏ q : Quotient π, (C q).coeff (f q)) *
          (homCount (attachStarFTree R π (fun q ↦ (C q).tree (f q))).struct X : ℚ) := by
  classical
  intro C
  let Tset := @Finset.filter _
    (fun t : Fin (σ.arity R) → δ ↦ t ∈ X.rel R ∧ ∀ u v, π.r u v → t u = t v)
    (Classical.decPred _) Finset.univ
  have hLHS : (leCnt X pX R π cls : ℚ) =
      ∑ t ∈ Tset, ∏ q : Quotient π, evalComb (C q) X (t q.out) := by
    have hcard : leCnt X pX R π cls =
        (Tset.filter (fun t ↦ ∀ q : Quotient π, pX (t q.out) = cls q)).card := by
      unfold leCnt; congr 1; ext t
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hker, hcls⟩
        exact ⟨⟨hm, hker⟩, fun q ↦ by rw [hcls q.out, Quotient.out_eq q]⟩
      · rintro ⟨⟨hm, hker⟩, hcls⟩
        refine ⟨hm, hker, fun u ↦ ?_⟩
        rw [hker u (Quotient.mk π u).out
          (Quotient.exact (Quotient.out_eq (Quotient.mk π u)).symm)]
        exact hcls (Quotient.mk π u)
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp_rw [C, hindX]
    by_cases hall : ∀ q : Quotient π, pX (t q.out) = cls q
    · simp [hall]
    · simp only [hall, ite_false, Nat.cast_zero]
      push Not at hall
      obtain ⟨q, hq⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])).symm
  rw [hLHS]
  have hterm : ∀ t ∈ Tset,
      (∏ q : Quotient π, evalComb (C q) X (t q.out)) =
        ∑ f : (q : Quotient π) → Fin (C q).len,
          (∏ q : Quotient π, (C q).coeff (f q)) *
            ∏ q : Quotient π,
              (homAt ((C q).tree (f q)).struct ((C q).tree (f q)).root X (t q.out) : ℚ) := by
    intro t _; simp only [evalComb]; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.prod_mul_distrib
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  rw [homCount_attachStarFTree R π (fun q ↦ (C q).tree (f q)) X, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (Nat.cast_prod _ _).symm

private theorem leCntAt_eq_sum_attachStar {σ : RelSignature.{u}}
    {δ : Type*} [Fintype δ] (X : RelStructure σ δ) {m : ℕ} (pX : δ → Fin m)
    (ind : Fin m → FTreeComb σ)
    (hindX : ∀ i z, evalComb (ind i) X z = if pX z = i then 1 else 0)
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) [DecidableRel π.r]
    (q₀ : Quotient π) (cls : Quotient π → Fin m) (z : δ) :
    let C : Quotient π → FTreeComb σ := fun q ↦ ind (cls q)
    (leCntAt X pX z R π q₀ cls : ℚ) =
      ∑ f : (q : Quotient π) → Fin (C q).len,
        (∏ q : Quotient π, (C q).coeff (f q)) *
          (homAt (attachStarFTree R π (fun q ↦ (C q).tree (f q))).struct
            ((attachStarFTree R π (fun q ↦ (C q).tree (f q))).emb q₀) X z : ℚ) := by
  classical
  intro C
  let Tset := @Finset.filter _
    (fun t : Fin (σ.arity R) → δ ↦ t ∈ X.rel R ∧ (∀ u v, π.r u v → t u = t v) ∧ t q₀.out = z)
    (Classical.decPred _) Finset.univ
  have hLHS : (leCntAt X pX z R π q₀ cls : ℚ) =
      ∑ t ∈ Tset, ∏ q : Quotient π, evalComb (C q) X (t q.out) := by
    have hcard : leCntAt X pX z R π q₀ cls =
        (Tset.filter (fun t ↦ ∀ q : Quotient π, pX (t q.out) = cls q)).card := by
      unfold leCntAt; congr 1; ext t
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hker, hz, hcls⟩
        exact ⟨⟨hm, hker, hz⟩, fun q ↦ by rw [hcls q.out, Quotient.out_eq q]⟩
      · rintro ⟨⟨hm, hker, hz⟩, hcls⟩
        refine ⟨hm, hker, hz, fun u ↦ ?_⟩
        rw [hker u (Quotient.mk π u).out
          (Quotient.exact (Quotient.out_eq (Quotient.mk π u)).symm)]
        exact hcls (Quotient.mk π u)
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp_rw [C, hindX]
    by_cases hall : ∀ q : Quotient π, pX (t q.out) = cls q
    · simp [hall]
    · simp only [hall, ite_false, Nat.cast_zero]
      push Not at hall
      obtain ⟨q, hq⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])).symm
  rw [hLHS]
  have hterm : ∀ t ∈ Tset,
      (∏ q : Quotient π, evalComb (C q) X (t q.out)) =
        ∑ f : (q : Quotient π) → Fin (C q).len,
          (∏ q : Quotient π, (C q).coeff (f q)) *
            ∏ q : Quotient π,
              (homAt ((C q).tree (f q)).struct ((C q).tree (f q)).root X (t q.out) : ℚ) := by
    intro t _; simp only [evalComb]; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.prod_mul_distrib
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  rw [homAt_attachStarFTree R π (fun q ↦ (C q).tree (f q)) q₀ X z, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (Nat.cast_prod _ _).symm

/-- Profile of a constraint: relation symbol, pairwise coordinate equality matrix, and coordinate
vertex classes. -/
private abbrev ConstraintProfile (σ : RelSignature.{u}) (m : ℕ) :=
  Σ R : σ.Rel, (Fin (σ.arity R) → Fin (σ.arity R) → Bool) × (Fin (σ.arity R) → Fin m)

private theorem validProf_of_constraint {σ : RelSignature.{u}} {δ : Type*} [DecidableEq δ]
    (X : RelStructure σ δ) {m : ℕ} (pX : δ → Fin m) (c : Constraint X) :
    Equivalence (fun u v : Fin (σ.arity c.rel) ↦ decide (c.tuple u = c.tuple v) = true) ∧
      ∀ u v : Fin (σ.arity c.rel),
        decide (c.tuple u = c.tuple v) = true → pX (c.tuple u) = pX (c.tuple v) :=
  ⟨⟨fun _ ↦ by simp, fun {_ _} h ↦ by simpa using (of_decide_eq_true h).symm,
    fun {_ _ _} h1 h2 ↦ by simpa using (of_decide_eq_true h1).trans (of_decide_eq_true h2)⟩,
   fun _ _ h ↦ congrArg pX (of_decide_eq_true h)⟩

private theorem card_constraints_of_profile {σ : RelSignature.{u}}
    {δ : Type*} [Fintype δ] [DecidableEq δ] (X : RelStructure σ δ)
    {m : ℕ} (pX : δ → Fin m)
    (R : σ.Rel) (eqB : Fin (σ.arity R) → Fin (σ.arity R) → Bool)
    (cls : Fin (σ.arity R) → Fin m)
    (hvalid : Equivalence (fun u v ↦ eqB u v = true) ∧
      ∀ u v, eqB u v = true → cls u = cls v) :
    let π : Setoid (Fin (σ.arity R)) := ⟨fun u v ↦ eqB u v = true, hvalid.1⟩
    let clsQ : Quotient π → Fin m := Quotient.lift cls hvalid.2
    Nat.card {c : Constraint X //
        (⟨c.rel, (fun u v ↦ decide (c.tuple u = c.tuple v), fun u ↦ pX (c.tuple u))⟩ :
          ConstraintProfile σ m) = ⟨R, (eqB, cls)⟩} = exactCnt X pX R π clsQ := by
  classical
  cases nonempty_fintype σ.Rel
  intro π clsQ
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold exactCnt
  refine Finset.card_bij (fun (c : Constraint X) hc ↦
      have hR : c.rel = R := congrArg Sigma.fst (Finset.mem_filter.1 hc).2
      fun u ↦ c.tuple (hR.symm ▸ u)) ?_ ?_ ?_
  · intro c hc
    have hEq := (Finset.mem_filter.1 hc).2
    cases c with | mk Rc tc mc =>
    have hR : Rc = R := congrArg Sigma.fst hEq; subst hR
    have hp : (fun u v ↦ decide (tc u = tc v), fun u ↦ pX (tc u)) = (eqB, cls) :=
      eq_of_heq (Sigma.mk.inj hEq).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨mc, fun u v ↦ ?_, fun u ↦ congrFun (congrArg Prod.snd hp) u⟩
    have h1 : decide (tc u = tc v) = eqB u v := congrFun (congrFun (congrArg Prod.fst hp) u) v
    exact (decide_eq_true_iff (p := tc u = tc v)).symm.trans (by rw [h1]; exact Iff.rfl)
  · intro c₁ hc₁ c₂ hc₂ heq
    have hEq₁ := (Finset.mem_filter.1 hc₁).2
    have hEq₂ := (Finset.mem_filter.1 hc₂).2
    cases c₁ with | mk R₁ t₁ m₁ => cases c₂ with | mk R₂ t₂ m₂ =>
    have hR₁ : R₁ = R := congrArg Sigma.fst hEq₁
    have hR₂ : R₂ = R := congrArg Sigma.fst hEq₂
    subst hR₁; subst hR₂
    exact Constraint.ext rfl (heq_of_eq heq)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨⟨R, t, ht.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    congr 1
    refine Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ ht.2.2 u)
    exact Bool.eq_iff_iff.2 ((decide_eq_true_iff (p := t u = t v)).trans (ht.2.1 u v))

private theorem card_hasLabel_vertices_of_profile {σ : RelSignature.{u}}
    {δ : Type*} [Fintype δ] (X : RelStructure σ δ) {m : ℕ} (pX : δ → Fin m)
    (sizeP : Fin m → ℕ)
    (hsize : ∀ i, (Finset.univ.filter fun a : δ ↦ pX a = i).card = sizeP i)
    (c : Constraint X) (R : σ.Rel) (eqB : Fin (σ.arity R) → Fin (σ.arity R) → Bool)
    (cls : Fin (σ.arity R) → Fin m)
    (hR : c.rel = R)
    (heqB : ∀ u v : Fin (σ.arity R), c.tuple (hR.symm ▸ u) = c.tuple (hR.symm ▸ v) ↔ eqB u v = true)
    (hcls : ∀ u : Fin (σ.arity R), pX (c.tuple (hR.symm ▸ u)) = cls u)
    (i : Fin m) (l : Label σ) :
    Nat.card {a : δ // pX a = i ∧ HasLabel X a c l} =
      @dite ℕ (l.rel = R) (Classical.dec _)
        (fun hRl ↦
          let S : Finset (Fin (σ.arity R)) := hRl ▸ l.pos
          @dite ℕ S.Nonempty (Classical.dec _)
            (fun hS ↦
              @ite ℕ (cls hS.choose = i ∧ ∀ u, eqB u hS.choose = true ↔ u ∈ S)
                (Classical.dec _) 1 0)
            (fun _ ↦
              sizeP i - (@Finset.filter _ (fun u : Fin (σ.arity R) ↦
                cls u = i ∧ ∀ v : Fin (σ.arity R), v < u → eqB v u ≠ true)
                (Classical.decPred _) Finset.univ).card))
        (fun _ ↦ 0) := by
  classical
  cases c with | mk Rc tc mc =>
  dsimp only at hR; subst hR
  dsimp only at heqB hcls
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hRl : l.rel = Rc
  · cases l with | mk Rl pos =>
    dsimp only at hRl; subst hRl
    simp only [dite_true]
    by_cases hS : pos.Nonempty
    · simp only [hS, dite_true]
      have hu₀ : hS.choose ∈ pos := hS.choose_spec
      split_ifs with hcond
      · rw [Finset.card_eq_one]
        refine ⟨tc hS.choose, ?_⟩
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hlab⟩; rcases hasLabel_iff.1 hlab with ⟨_, hpos⟩
          exact ((hpos hS.choose).2 hu₀).symm
        · rintro rfl
          exact ⟨(hcls hS.choose).trans hcond.1,
            hasLabel_iff.2 ⟨rfl, fun u ↦ (heqB u hS.choose).trans (hcond.2 u)⟩⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _ ⟨hpa, hlab⟩
        rcases hasLabel_iff.1 hlab with ⟨_, hpos⟩
        have hau : tc hS.choose = a := (hpos hS.choose).2 hu₀
        apply hcond
        refine ⟨(hcls hS.choose).symm.trans (hau ▸ hpa), fun u ↦ ?_⟩
        rw [← heqB u hS.choose, hau]; exact hpos u
    · simp only [hS, dite_false]
      have hpos_empty : pos = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS
      subst hpos_empty
      have hlab_empty : ∀ a : δ, HasLabel X a ⟨Rl, tc, mc⟩ ⟨Rl, ∅⟩ ↔ ∀ u, tc u ≠ a := fun a ↦ by
        rw [hasLabel_iff]; simp
      let hit : Finset δ := Finset.univ.filter fun a : δ ↦ pX a = i ∧ ∃ u, tc u = a
      have hpart : (Finset.univ.filter fun a : δ ↦ pX a = i).card =
          (Finset.univ.filter fun a : δ ↦
            pX a = i ∧ HasLabel X a ⟨Rl, tc, mc⟩ ⟨Rl, ∅⟩).card + hit.card := by
        simp only [hit, Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hlab_empty a]
        by_cases hpa : pX a = i
        · by_cases hex : ∃ u, tc u = a
          · have hnot : ¬∀ u, tc u ≠ a := fun hall ↦ by rcases hex with ⟨u, hu⟩; exact hall u hu
            simp [hpa, hex, hnot]
          · have hall : ∀ u, tc u ≠ a := fun u hu ↦ hex ⟨u, hu⟩
            simp [hpa, hall]
        · simp [hpa]
      have hhit_card : hit.card = (@Finset.filter _ (fun u : Fin (σ.arity Rl) ↦
          cls u = i ∧ ∀ v : Fin (σ.arity Rl), v < u → eqB v u ≠ true)
          (Classical.decPred _) Finset.univ).card := by
        symm
        refine Finset.card_bij (fun u _ ↦ tc u) ?_ ?_ ?_
        · intro u hu
          rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hu
          simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(hcls u).trans hu.2.1, ⟨u, rfl⟩⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hu₁ hu₂
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hu₂.2.2 u₁ hlt ((heqB u₁ u₂).1 heq)
          · exact hu₁.2.2 u₂ hgt ((heqB u₂ u₁).1 heq.symm)
        · intro a ha
          simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          obtain ⟨hpa, u_ex, hu_ex⟩ := ha
          let S_a : Finset (Fin (σ.arity Rl)) := Finset.univ.filter fun u ↦ tc u = a
          have hSa_ne : S_a.Nonempty := ⟨u_ex, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu_ex⟩⟩
          let u₀ := S_a.min' hSa_ne
          have hu₀_mem : tc u₀ = a := (Finset.mem_filter.1 (Finset.min'_mem S_a hSa_ne)).2
          refine ⟨u₀, ?_, hu₀_mem⟩
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          refine ⟨Finset.mem_univ _, (hcls u₀).symm.trans (hu₀_mem ▸ hpa), fun v hv hvu ↦ ?_⟩
          exact not_lt_of_ge (Finset.min'_le S_a v
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, ((heqB v u₀).2 hvu).trans hu₀_mem⟩)) hv
      rw [hsize i] at hpart; rw [← hhit_card]; omega
  · simp only [hRl, dite_false]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ ⟨_, hlab⟩; exact hRl (hasLabel_iff.1 hlab).1.symm

/-! ### 4. Theorem 2 `(4) → (3)` and Full Theorem 2 Equivalences -/

private theorem card_hasLabel_constraints_of_profile {σ : RelSignature.{u}}
    {δ : Type*} [Fintype δ] [DecidableEq δ] (X : RelStructure σ δ)
    {m : ℕ} (pX : δ → Fin m)
    (R : σ.Rel) (eqB : Fin (σ.arity R) → Fin (σ.arity R) → Bool)
    (cls : Fin (σ.arity R) → Fin m)
    (hvalid : Equivalence (fun u v ↦ eqB u v = true) ∧
      ∀ u v, eqB u v = true → cls u = cls v)
    (x : δ) (l : Label σ) :
    let π : Setoid (Fin (σ.arity R)) := ⟨fun u v ↦ eqB u v = true, hvalid.1⟩
    let clsQ : Quotient π → Fin m := Quotient.lift cls hvalid.2
    Nat.card {c : Constraint X //
        (⟨c.rel, (fun u v ↦ decide (c.tuple u = c.tuple v), fun u ↦ pX (c.tuple u))⟩ :
          ConstraintProfile σ m) = ⟨R, (eqB, cls)⟩ ∧ HasLabel X x c l} =
      @dite ℕ (l.rel = R) (Classical.dec _)
        (fun hRl ↦
          let S : Finset (Fin (σ.arity R)) := hRl ▸ l.pos
          @dite ℕ S.Nonempty (Classical.dec _)
            (fun hS ↦
              @ite ℕ (∀ u, π.r u hS.choose ↔ u ∈ S) (Classical.dec _)
                (exactCntAt X pX x R π (Quotient.mk π hS.choose) clsQ) 0)
            (fun _ ↦
              exactCnt X pX R π clsQ -
                @Finset.sum (Quotient π) ℕ _
                  (@Finset.univ (Quotient π) (@Quotient.fintype _ _ π (Classical.decRel _)))
                  (fun q ↦ exactCntAt X pX x R π q clsQ)))
        (fun _ ↦ 0) := by
  classical
  cases nonempty_fintype σ.Rel
  intro π clsQ
  have hprof_iff : ∀ (c : Constraint X),
      (⟨c.rel, (fun u v ↦ decide (c.tuple u = c.tuple v), fun u ↦ pX (c.tuple u))⟩ :
        ConstraintProfile σ m) = ⟨R, (eqB, cls)⟩ ↔
      ∃ hR : c.rel = R,
        (∀ u v, c.tuple (hR.symm ▸ u) = c.tuple (hR.symm ▸ v) ↔ π.r u v) ∧
        ∀ u, pX (c.tuple (hR.symm ▸ u)) = clsQ (Quotient.mk π u) := by
    intro c; cases c with | mk Rc tc mc =>
    constructor
    · intro h
      have hR : Rc = R := congrArg Sigma.fst h; subst hR
      have hp : (fun u v ↦ decide (tc u = tc v), fun u ↦ pX (tc u)) = (eqB, cls) :=
        eq_of_heq (Sigma.mk.inj h).2
      refine ⟨rfl, fun u v ↦ ?_, fun u ↦ congrFun (congrArg Prod.snd hp) u⟩
      have h1 : decide (tc u = tc v) = eqB u v := congrFun (congrFun (congrArg Prod.fst hp) u) v
      exact (decide_eq_true_iff (p := tc u = tc v)).symm.trans (by rw [h1]; exact Iff.rfl)
    · rintro ⟨hR, hiff, hcls⟩; subst hR; congr 1
      refine Prod.ext (funext fun u ↦ funext fun v ↦ ?_) (funext fun u ↦ hcls u)
      exact Bool.eq_iff_iff.2 ((decide_eq_true_iff (p := tc u = tc v)).trans (hiff u v))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hRl : l.rel = R
  · cases l with | mk Rl pos =>
    dsimp only at hRl; subst hRl; simp only [dite_true]
    by_cases hS : pos.Nonempty
    · simp only [hS, dite_true]
      have hu₀ : hS.choose ∈ pos := hS.choose_spec
      split_ifs with hmatch
      · unfold exactCntAt
        refine Finset.card_bij (fun (c : Constraint X) hc ↦
            have hc' := (Finset.mem_filter.1 hc).2
            have hR : c.rel = Rl := ((hprof_iff c).1 hc'.1).choose
            fun u ↦ c.tuple (hR.symm ▸ u)) ?_ ?_ ?_
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          obtain ⟨hR, hiff, hcls⟩ := (hprof_iff c).1 hc.1
          cases c with | mk Rc tc mc =>
          dsimp only at hR; subst hR
          dsimp only at hiff hcls
          rcases hasLabel_iff.1 hc.2 with ⟨_, hpos⟩
          have htu₀ : tc hS.choose = x := (hpos hS.choose).2 hu₀
          have hqout : tc (Quotient.mk π hS.choose).out = x := by
            rw [← htu₀]
            exact (hiff _ _).2 (Quotient.exact (Quotient.out_eq (Quotient.mk π hS.choose)))
          exact ⟨mc, hiff, hqout, hcls⟩
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          obtain ⟨hR₁, _, _⟩ := (hprof_iff c₁).1 hc₁.1
          obtain ⟨hR₂, _, _⟩ := (hprof_iff c₂).1 hc₂.1
          cases c₁ with | mk R₁ t₁ m₁ => cases c₂ with | mk R₂ t₂ m₂ =>
          dsimp only at hR₁ hR₂; subst hR₁; subst hR₂
          exact Constraint.ext rfl (heq_of_eq heq)
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          obtain ⟨hm, hiff, hqout, hcls⟩ := ht
          have htu₀ : t hS.choose = x := by
            rw [← hqout]
            exact (hiff _ _).2 (Quotient.exact (Quotient.out_eq (Quotient.mk π hS.choose)).symm)
          refine ⟨⟨Rl, t, hm⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(hprof_iff ⟨Rl, t, hm⟩).2 ⟨rfl, hiff, hcls⟩, hasLabel_iff.2 ⟨rfl, fun u ↦ ?_⟩⟩
          rw [← htu₀]; exact (hiff u hS.choose).trans (hmatch u)
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _ ⟨hprof, hlab⟩
        obtain ⟨hR, hiff, _⟩ := (hprof_iff c).1 hprof
        cases c with | mk Rc tc mc =>
        dsimp only at hR; subst hR
        dsimp only at hiff
        rcases hasLabel_iff.1 hlab with ⟨_, hpos⟩
        have htu₀ : tc hS.choose = x := (hpos hS.choose).2 hu₀
        apply hmatch; intro u; rw [← hiff u hS.choose, htu₀]; exact hpos u
    · simp only [hS, dite_false]
      have hpos_empty : pos = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS
      subst hpos_empty
      let AllT := Finset.univ.filter fun t : Fin (σ.arity Rl) → δ ↦
        t ∈ X.rel Rl ∧ (∀ u v, t u = t v ↔ π.r u v) ∧ ∀ u, pX (t u) = clsQ (Quotient.mk π u)
      let MissT := AllT.filter fun t ↦ ∀ u, t u ≠ x
      let HitT (q : Quotient π) := AllT.filter fun t ↦ t q.out = x
      have hmiss_card : (Finset.univ.filter fun c : Constraint X ↦
          (⟨c.rel, (fun u v ↦ decide (c.tuple u = c.tuple v), fun u ↦ pX (c.tuple u))⟩ :
            ConstraintProfile σ m) = ⟨Rl, (eqB, cls)⟩ ∧ HasLabel X x c ⟨Rl, ∅⟩).card =
          MissT.card := by
        refine Finset.card_bij (fun (c : Constraint X) hc ↦
            have hc' := (Finset.mem_filter.1 hc).2
            have hR : c.rel = Rl := ((hprof_iff c).1 hc'.1).choose
            fun u ↦ c.tuple (hR.symm ▸ u)) ?_ ?_ ?_
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          obtain ⟨hR, hiff, hcls⟩ := (hprof_iff c).1 hc.1
          cases c with | mk Rc tc mc =>
          dsimp only at hR; subst hR
          dsimp only at hiff hcls
          rcases hasLabel_iff.1 hc.2 with ⟨_, hpos⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, mc, hiff, hcls⟩,
            fun u hu ↦ by simpa using (hpos u).1 hu⟩
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          obtain ⟨hR₁, _, _⟩ := (hprof_iff c₁).1 hc₁.1
          obtain ⟨hR₂, _, _⟩ := (hprof_iff c₂).1 hc₂.1
          cases c₁ with | mk R₁ t₁ m₁ => cases c₂ with | mk R₂ t₂ m₂ =>
          dsimp only at hR₁ hR₂; subst hR₁; subst hR₂
          exact Constraint.ext rfl (heq_of_eq heq)
        · intro t ht
          simp only [MissT, AllT, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          obtain ⟨⟨hm, hiff, hcls⟩, hmiss⟩ := ht
          refine ⟨⟨Rl, t, hm⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(hprof_iff ⟨Rl, t, hm⟩).2 ⟨rfl, hiff, hcls⟩,
            hasLabel_iff.2 ⟨rfl, fun u ↦ by simp [hmiss u]⟩⟩
      have hhit_card : ∀ q : Quotient π, (HitT q).card = exactCntAt X pX x Rl π q clsQ := fun q ↦ by
        unfold exactCntAt; congr 1; ext t
        simp only [HitT, AllT, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hpart : AllT.card = MissT.card + ∑ q : Quotient π, (HitT q).card := by
        simp only [MissT, HitT, Finset.card_filter]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        simp only [AllT, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        by_cases hall : ∀ u, t u ≠ x
        · simp [hall]
        · push Not at hall; obtain ⟨u₀, hu₀⟩ := hall
          have hq0 : t (Quotient.mk π u₀).out = x := by
            rw [← hu₀]; exact (ht.2.1 _ _).2 (Quotient.exact (Quotient.out_eq (Quotient.mk π u₀)))
          have huniq : ∀ q : Quotient π, t q.out = x ↔ q = Quotient.mk π u₀ := fun q ↦
            ⟨fun hq ↦ by
              rw [← Quotient.out_eq q]
              exact Quotient.sound ((ht.2.1 q.out u₀).1 (hq.trans hu₀.symm)),
             fun h ↦ h ▸ hq0⟩
          have hone : ∑ q : Quotient π, (if t q.out = x then 1 else 0) = 1 := by
            simp_rw [huniq]; simp
          have hnot : ¬∀ u, t u ≠ x := fun h ↦ h u₀ hu₀
          simp [hnot, hone]
      rw [hmiss_card]
      have hall_eq : AllT.card = exactCnt X pX Rl π clsQ := by
        unfold exactCnt; congr 1; ext t; simp [AllT]
      have hsum_eq :
          @Finset.sum (Quotient π) ℕ _
            (@Finset.univ (Quotient π) (@Quotient.fintype _ _ π (Classical.decRel _)))
            (fun q ↦ exactCntAt X pX x Rl π q clsQ) =
          ∑ q : Quotient π, (HitT q).card := by
        simp_rw [← hhit_card]
      rw [hsum_eq, ← hall_eq, hpart, Nat.add_sub_cancel]
  · simp only [hRl, dite_false]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ ⟨hprof, hlab⟩
    exact hRl ((hasLabel_iff.1 hlab).1.symm.trans (congrArg Sigma.fst hprof))

/-- Theorem 2 `(4) → (3)`: if finite relational structures `A` and `B` have identical homomorphism
counts from every finite `σ`-ftree, then they admit a common equitable partition. -/
theorem hasCommonEquitablePartition_of_homCount_ftree {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Finite α] [Finite β]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (hftree : ∀ (N : ℕ) (T : RelStructure σ (Fin N)), IsFTree T → homCount T A = homCount T B) :
    HasCommonEquitablePartition A B := by
  classical
  cases nonempty_fintype σ.Rel
  cases nonempty_fintype α
  cases nonempty_fintype β
  let U := α ⊕ β
  let evalU (τ : RootedFTree σ) : U → ℚ :=
    Sum.elim (fun a ↦ (homAt τ.struct τ.root A a : ℚ)) (fun b ↦ (homAt τ.struct τ.root B b : ℚ))
  let evalCombU (C : FTreeComb σ) : U → ℚ := Sum.elim (evalComb C A) (evalComb C B)
  have hevalCombU_sum : ∀ C : FTreeComb σ,
      ∑ a : α, evalComb C A a = ∑ b : β, evalComb C B b := by
    intro C; simp only [evalComb]
    rw [Finset.sum_comm (s := (Finset.univ : Finset α)),
      Finset.sum_comm (s := (Finset.univ : Finset β))]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 1
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← homCount_eq_sum_homAt, ← homCount_eq_sum_homAt,
      hftree (C.tree idx).size (C.tree idx).struct (C.tree idx).isFTree]
  let relU : Setoid U := Setoid.ker (fun x (τ : RootedFTree σ) ↦ evalU τ x)
  let m : ℕ := Fintype.card (Quotient relU)
  let eP : Quotient relU ≃ Fin m := Fintype.equivFin (Quotient relU)
  let pU : U → Fin m := fun x ↦ eP (Quotient.mk relU x)
  let pA : α → Fin m := fun a ↦ pU (.inl a)
  let pB : β → Fin m := fun b ↦ pU (.inr b)
  have hpU_eq_iff : ∀ x y : U, pU x = pU y ↔ ∀ τ : RootedFTree σ, evalU τ x = evalU τ y :=
    fun x y ↦ ⟨fun h τ ↦ congrFun (Quotient.exact (eP.injective h)) τ,
      fun h ↦ congrArg eP (Quotient.sound (funext h))⟩
  have hpU_surj : Function.Surjective pU := fun i ↦ by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective (s := relU) (eP.symm i)
    exact ⟨x, by simp [pU, hx]⟩
  let rep : Fin m → U := fun i ↦ (hpU_surj i).choose
  have hrep : ∀ i : Fin m, pU (rep i) = i := fun i ↦ (hpU_surj i).choose_spec
  have hsep : ∀ i j : Fin m, j ≠ i → ∃ τ : RootedFTree σ, evalU τ (rep i) ≠ evalU τ (rep j) := by
    intro i j hne; by_contra hall; push Not at hall
    have : pU (rep i) = pU (rep j) := (hpU_eq_iff _ _).2 hall
    rw [hrep i, hrep j] at this; exact hne this.symm
  let factor (i j : Fin m) : FTreeComb σ :=
    if h : j = i then constComb σ 1
    else
      let τ := (hsep i j h).choose
      scaleComb ((evalU τ (rep i) - evalU τ (rep j))⁻¹)
        (addComb (singleComb τ) (constComb σ (-(evalU τ (rep j)))))
  let ind (i : Fin m) : FTreeComb σ :=
    prodListComb ((Finset.univ : Finset (Fin m)).toList.map (factor i))
  have hind_eval : ∀ (i : Fin m) (x : U),
      evalCombU (ind i) x = if pU x = i then 1 else 0 := by
    intro i x
    have hprod_eval : ∀ L : List (FTreeComb σ),
        evalCombU (prodListComb L) x = (L.map fun C ↦ evalCombU C x).prod := fun L ↦ by
      cases x with
      | inl a => exact evalComb_prodListComb L A a
      | inr b => exact evalComb_prodListComb L B b
    rw [hprod_eval, List.map_map]
    by_cases hpx : pU x = i
    · simp only [hpx, ite_true]
      refine List.prod_eq_one fun q hq ↦ ?_
      rcases List.mem_map.1 hq with ⟨j, _, rfl⟩
      dsimp only [Function.comp_apply, factor]
      by_cases hji : j = i
      · simp only [hji, dite_true]; cases x <;> simp [evalCombU, evalComb_constComb]
      · simp only [hji, dite_false]
        let τ := (hsep i j hji).choose
        have hne : evalU τ (rep i) - evalU τ (rep j) ≠ 0 :=
          sub_ne_zero.2 (hsep i j hji).choose_spec
        have hτx : evalU τ x = evalU τ (rep i) :=
          (hpU_eq_iff x (rep i)).1 (hpx.trans (hrep i).symm) τ
        cases x with
        | inl a =>
          simp only [evalCombU, Sum.elim_inl, evalComb_scaleComb, evalComb_addComb,
            evalComb_singleComb, evalComb_constComb]
          change (evalU τ (rep i) - evalU τ (rep j))⁻¹ * (evalU τ (.inl a) + -evalU τ (rep j)) = 1
          rw [hτx, ← sub_eq_add_neg, inv_mul_cancel₀ hne]
        | inr b =>
          simp only [evalCombU, Sum.elim_inr, evalComb_scaleComb, evalComb_addComb,
            evalComb_singleComb, evalComb_constComb]
          change (evalU τ (rep i) - evalU τ (rep j))⁻¹ * (evalU τ (.inr b) + -evalU τ (rep j)) = 1
          rw [hτx, ← sub_eq_add_neg, inv_mul_cancel₀ hne]
    · simp only [hpx, ite_false]
      refine List.prod_eq_zero (List.mem_map.2
        ⟨pU x, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩)
      dsimp only [Function.comp_apply, factor]; simp only [hpx, dite_false]
      let τ := (hsep i (pU x) hpx).choose
      have hτx : evalU τ x = evalU τ (rep (pU x)) :=
        (hpU_eq_iff x (rep (pU x))).1 (hrep (pU x)).symm τ
      cases x with
      | inl a =>
        simp only [evalCombU, Sum.elim_inl, evalComb_scaleComb, evalComb_addComb,
          evalComb_singleComb, evalComb_constComb]
        change (evalU τ (rep i) - evalU τ (rep (pU (.inl a))))⁻¹ *
          (evalU τ (.inl a) + -evalU τ (rep (pU (.inl a)))) = 0
        rw [hτx, add_neg_cancel, mul_zero]
      | inr b =>
        simp only [evalCombU, Sum.elim_inr, evalComb_scaleComb, evalComb_addComb,
          evalComb_singleComb, evalComb_constComb]
        change (evalU τ (rep i) - evalU τ (rep (pU (.inr b))))⁻¹ *
          (evalU τ (.inr b) + -evalU τ (rep (pU (.inr b)))) = 0
        rw [hτx, add_neg_cancel, mul_zero]
  have hpCard_finset : ∀ i : Fin m,
      (Finset.univ.filter fun a : α ↦ pA a = i).card =
        (Finset.univ.filter fun b : β ↦ pB b = i).card := fun i ↦ by
    have hsum := hevalCombU_sum (ind i)
    have hA : ∑ a : α, evalComb (ind i) A a =
        ((Finset.univ.filter fun a : α ↦ pA a = i).card : ℚ) := by
      simp_rw [show ∀ a : α, evalComb (ind i) A a = if pA a = i then 1 else 0 from
        fun a ↦ hind_eval i (.inl a), Finset.sum_boole]
    have hB : ∑ b : β, evalComb (ind i) B b =
        ((Finset.univ.filter fun b : β ↦ pB b = i).card : ℚ) := by
      simp_rw [show ∀ b : β, evalComb (ind i) B b = if pB b = i then 1 else 0 from
        fun b ↦ hind_eval i (.inr b), Finset.sum_boole]
    rw [hA, hB] at hsum; exact Nat.cast_injective hsum
  have hpCard : ∀ i : Fin m, Nat.card {a : α // pA a = i} = Nat.card {b : β // pB b = i} := by
    intro i; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]; exact hpCard_finset i
  have hleCnt : ∀ (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) (cls : Quotient π → Fin m),
      leCnt A pA R π cls = leCnt B pB R π cls := by
    intro R π cls
    have hA := leCnt_eq_sum_attachStar A pA ind (fun i a ↦ hind_eval i (.inl a)) R π cls
    have hB := leCnt_eq_sum_attachStar B pB ind (fun i b ↦ hind_eval i (.inr b)) R π cls
    have hEq : (leCnt A pA R π cls : ℚ) = (leCnt B pB R π cls : ℚ) := by
      rw [hA, hB]
      refine Finset.sum_congr rfl fun f _ ↦ ?_; congr 1
      let Att := attachStarFTree R π (fun q ↦ (ind (cls q)).tree (f q))
      have hfin : Fintype Att.carrier := Att.fintype
      exact congrArg (Nat.cast : ℕ → ℚ)
        (homCount_eq_of_forall_fin_ftree hftree Att.struct Att.isFTree)
    exact Nat.cast_injective hEq
  let leCntAtU (x : U) (R : σ.Rel) (π : Setoid (Fin (σ.arity R)))
      (q₀ : Quotient π) (cls : Quotient π → Fin m) : ℕ :=
    Sum.elim (fun a ↦ leCntAt A pA a R π q₀ cls) (fun b ↦ leCntAt B pB b R π q₀ cls) x
  let exactCntAtU (x : U) (R : σ.Rel) (π : Setoid (Fin (σ.arity R)))
      (q₀ : Quotient π) (cls : Quotient π → Fin m) : ℕ :=
    Sum.elim (fun a ↦ exactCntAt A pA a R π q₀ cls) (fun b ↦ exactCntAt B pB b R π q₀ cls) x
  have hleCntAt : ∀ (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) (q₀ : Quotient π)
      (cls : Quotient π → Fin m) (x y : U),
      pU x = pU y → leCntAtU x R π q₀ cls = leCntAtU y R π q₀ cls := by
    intro R π q₀ cls x y hxy
    let C : Quotient π → FTreeComb σ := fun q ↦ ind (cls q)
    let τ_of (f : (q : Quotient π) → Fin (C q).len) : RootedFTree σ :=
      let Att := attachStarFTree R π (fun q ↦ (C q).tree (f q))
      let e := @Fintype.equivFin Att.carrier Att.fintype
      { size := @Fintype.card Att.carrier Att.fintype
        struct := relStructureMap Att.struct e
        isFTree := (isFTree_iff_of_relIso (relIsoMap Att.struct e)).1 Att.isFTree
        root := (relIsoMap Att.struct e).toEquiv (Att.emb q₀) }
    have hEqU : ∀ z : U, (leCntAtU z R π q₀ cls : ℚ) =
        ∑ f : (q : Quotient π) → Fin (C q).len,
          (∏ q : Quotient π, (C q).coeff (f q)) * evalU (τ_of f) z := by
      intro z
      cases z with
      | inl a =>
        change (leCntAt A pA a R π q₀ cls : ℚ) = _
        rw [leCntAt_eq_sum_attachStar A pA ind (fun i a' ↦ hind_eval i (.inl a')) R π q₀ cls a]
        refine Finset.sum_congr rfl fun f _ ↦ ?_; congr 1
        let Att := attachStarFTree R π (fun q ↦ (C q).tree (f q))
        exact congrArg (Nat.cast : ℕ → ℚ)
          (homAt_eq_of_relIso (relIsoMap Att.struct (@Fintype.equivFin Att.carrier Att.fintype))
            (Att.emb q₀) A a)
      | inr b =>
        change (leCntAt B pB b R π q₀ cls : ℚ) = _
        rw [leCntAt_eq_sum_attachStar B pB ind (fun i b' ↦ hind_eval i (.inr b')) R π q₀ cls b]
        refine Finset.sum_congr rfl fun f _ ↦ ?_; congr 1
        let Att := attachStarFTree R π (fun q ↦ (C q).tree (f q))
        exact congrArg (Nat.cast : ℕ → ℚ)
          (homAt_eq_of_relIso (relIsoMap Att.struct (@Fintype.equivFin Att.carrier Att.fintype))
            (Att.emb q₀) B b)
    have hEq : (leCntAtU x R π q₀ cls : ℚ) = (leCntAtU y R π q₀ cls : ℚ) := by
      rw [hEqU x, hEqU y]
      refine Finset.sum_congr rfl fun f _ ↦ by rw [(hpU_eq_iff x y).1 hxy (τ_of f)]
    exact Nat.cast_injective hEq
  have hexactCnt : ∀ (K : ℕ) (R : σ.Rel) (π : Setoid (Fin (σ.arity R)))
      (cls : Quotient π → Fin m),
      @Fintype.card (Quotient π) (by classical exact inferInstance) = K →
      exactCnt A pA R π cls = exactCnt B pB R π cls := by
    intro K; induction K using Nat.strong_induction_on with
    | ind K ih =>
      intro R π cls hK
      have hfinS : Finite (Setoid (Fin (σ.arity R))) := finite_setoid (Fin (σ.arity R))
      cases nonempty_fintype (Setoid (Fin (σ.arity R)))
      have hA := leCnt_eq_sum_exactCnt A pA R π cls
      have hB := leCnt_eq_sum_exactCnt B pB R π cls
      have hsum_eq :
          ∑ π' ∈ @Finset.filter _ (fun π' : Setoid (Fin (σ.arity R)) ↦
              π' ≠ π ∧ (∀ u v, π.r u v → π'.r u v) ∧
                ∀ u v, π'.r u v → cls (Quotient.mk π u) = cls (Quotient.mk π v))
              (Classical.decPred _) Finset.univ,
            exactCnt A pA R π' (fun q ↦ cls (Quotient.mk π q.out)) =
          ∑ π' ∈ @Finset.filter _ (fun π' : Setoid (Fin (σ.arity R)) ↦
              π' ≠ π ∧ (∀ u v, π.r u v → π'.r u v) ∧
                ∀ u v, π'.r u v → cls (Quotient.mk π u) = cls (Quotient.mk π v))
              (Classical.decPred _) Finset.univ,
            exactCnt B pB R π' (fun q ↦ cls (Quotient.mk π q.out)) := by
        refine Finset.sum_congr rfl fun π' hπ' ↦ ?_
        rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hπ'
        exact ih _ (hK ▸ card_quotient_lt_of_coarser_ne hπ'.2.2.1 hπ'.2.1.symm) R π' _ rfl
      have hle := hleCnt R π cls; rw [hA, hB, hsum_eq] at hle; exact Nat.add_right_cancel hle
  have hexactCntAt : ∀ (K : ℕ) (R : σ.Rel) (π : Setoid (Fin (σ.arity R)))
      (q₀ : Quotient π) (cls : Quotient π → Fin m) (x y : U),
      @Fintype.card (Quotient π) (by classical exact inferInstance) = K →
      pU x = pU y → exactCntAtU x R π q₀ cls = exactCntAtU y R π q₀ cls := by
    intro K; induction K using Nat.strong_induction_on with
    | ind K ih =>
      intro R π q₀ cls x y hK hxy
      have hfinS : Finite (Setoid (Fin (σ.arity R))) := finite_setoid (Fin (σ.arity R))
      cases nonempty_fintype (Setoid (Fin (σ.arity R)))
      have hdecomp : ∀ z : U,
          leCntAtU z R π q₀ cls = exactCntAtU z R π q₀ cls +
            ∑ π' ∈ @Finset.filter _ (fun π' : Setoid (Fin (σ.arity R)) ↦
                π' ≠ π ∧ (∀ u v, π.r u v → π'.r u v) ∧
                  ∀ u v, π'.r u v → cls (Quotient.mk π u) = cls (Quotient.mk π v))
                (Classical.decPred _) Finset.univ,
              exactCntAtU z R π' (Quotient.mk π' q₀.out) (fun q ↦ cls (Quotient.mk π q.out)) := by
        intro z; cases z with
        | inl a => exact leCntAt_eq_sum_exactCntAt A pA a R π q₀ cls
        | inr b => exact leCntAt_eq_sum_exactCntAt B pB b R π q₀ cls
      have hsum_eq :
          ∑ π' ∈ @Finset.filter _ (fun π' : Setoid (Fin (σ.arity R)) ↦
              π' ≠ π ∧ (∀ u v, π.r u v → π'.r u v) ∧
                ∀ u v, π'.r u v → cls (Quotient.mk π u) = cls (Quotient.mk π v))
              (Classical.decPred _) Finset.univ,
            exactCntAtU x R π' (Quotient.mk π' q₀.out) (fun q ↦ cls (Quotient.mk π q.out)) =
          ∑ π' ∈ @Finset.filter _ (fun π' : Setoid (Fin (σ.arity R)) ↦
              π' ≠ π ∧ (∀ u v, π.r u v → π'.r u v) ∧
                ∀ u v, π'.r u v → cls (Quotient.mk π u) = cls (Quotient.mk π v))
              (Classical.decPred _) Finset.univ,
            exactCntAtU y R π' (Quotient.mk π' q₀.out) (fun q ↦ cls (Quotient.mk π q.out)) := by
        refine Finset.sum_congr rfl fun π' hπ' ↦ ?_
        rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hπ'
        exact ih _ (hK ▸ card_quotient_lt_of_coarser_ne hπ'.2.2.1 hπ'.2.1.symm) R π'
          (Quotient.mk π' q₀.out) _ x y rfl hxy
      have hle := hleCntAt R π q₀ cls x y hxy
      rw [hdecomp x, hdecomp y, hsum_eq] at hle; exact Nat.add_right_cancel hle
  let n : ℕ := Fintype.card (ConstraintProfile σ m)
  let eQ : ConstraintProfile σ m ≃ Fin n := Fintype.equivFin (ConstraintProfile σ m)
  let profA (c : Constraint A) : ConstraintProfile σ m :=
    ⟨c.rel, (fun u v ↦ decide (c.tuple u = c.tuple v), fun u ↦ pA (c.tuple u))⟩
  let profB (c : Constraint B) : ConstraintProfile σ m :=
    ⟨c.rel, (fun u v ↦ decide (c.tuple u = c.tuple v), fun u ↦ pB (c.tuple u))⟩
  let qA : Constraint A → Fin n := fun c ↦ eQ (profA c)
  let qB : Constraint B → Fin n := fun c ↦ eQ (profB c)
  let sizeP : Fin m → ℕ := fun i ↦ (Finset.univ.filter fun a : α ↦ pA a = i).card
  let validProf (P : ConstraintProfile σ m) : Prop :=
    Equivalence (fun u v ↦ P.2.1 u v = true) ∧
      ∀ u v, P.2.1 u v = true → P.2.2 u = P.2.2 v
  let cParam (i : Fin m) (j : Fin n) (l : Label σ) : ℕ :=
    let P := eQ.symm j
    @dite ℕ (validProf P) (Classical.dec _)
      (fun hval ↦
        let π : Setoid (Fin (σ.arity P.1)) := ⟨fun u v ↦ P.2.1 u v = true, hval.1⟩
        let clsQ : Quotient π → Fin m := Quotient.lift P.2.2 hval.2
        @dite ℕ (l.rel = P.1) (Classical.dec _)
          (fun hRl ↦
            @dite ℕ (hRl ▸ l.pos : Finset (Fin (σ.arity P.1))).Nonempty (Classical.dec _)
              (fun hS ↦
                @ite ℕ (∀ u, π.r u hS.choose ↔ u ∈ (hRl ▸ l.pos : Finset (Fin (σ.arity P.1))))
                  (Classical.dec _)
                  (exactCntAtU (rep i) P.1 π (Quotient.mk π hS.choose) clsQ) 0)
              (fun _ ↦
                exactCnt A pA P.1 π clsQ -
                  @Finset.sum (Quotient π) ℕ _
                    (@Finset.univ (Quotient π) (@Quotient.fintype _ _ π (Classical.decRel _)))
                    (fun q ↦ exactCntAtU (rep i) P.1 π q clsQ)))
          (fun _ ↦ 0))
      (fun _ ↦ 0)
  let dParam (j : Fin n) (i : Fin m) (l : Label σ) : ℕ :=
    let P := eQ.symm j
    @dite ℕ (l.rel = P.1) (Classical.dec _)
      (fun hRl ↦
        let S : Finset (Fin (σ.arity P.1)) := hRl ▸ l.pos
        @dite ℕ S.Nonempty (Classical.dec _)
          (fun hS ↦
            @ite ℕ (P.2.2 hS.choose = i ∧ ∀ u, P.2.1 u hS.choose = true ↔ u ∈ S)
              (Classical.dec _) 1 0)
          (fun _ ↦
            sizeP i - (@Finset.filter _ (fun u : Fin (σ.arity P.1) ↦
              P.2.2 u = i ∧ ∀ v : Fin (σ.arity P.1), v < u → P.2.1 v u ≠ true)
              (Classical.decPred _) Finset.univ).card))
      (fun _ ↦ 0)
  refine hasCommonEquitablePartition_iff.2
    ⟨m, n, pA, pB, qA, qB, cParam, dParam, hpCard, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases hP : eQ.symm j with ⟨R, eqB, cls⟩
    have hq_iff_A : ∀ c : Constraint A, qA c = j ↔ profA c = ⟨R, (eqB, cls)⟩ := fun c ↦ by
      rw [← hP]; exact (eQ.eq_symm_apply).symm
    have hq_iff_B : ∀ c : Constraint B, qB c = j ↔ profB c = ⟨R, (eqB, cls)⟩ := fun c ↦ by
      rw [← hP]; exact (eQ.eq_symm_apply).symm
    by_cases hval : validProf ⟨R, (eqB, cls)⟩
    · let π : Setoid (Fin (σ.arity R)) := ⟨fun u v ↦ eqB u v = true, hval.1⟩
      let clsQ : Quotient π → Fin m := Quotient.lift cls hval.2
      simp_rw [hq_iff_A, hq_iff_B]
      rw [card_constraints_of_profile A pA R eqB cls hval,
        card_constraints_of_profile B pB R eqB cls hval]
      exact hexactCnt _ R π clsQ rfl
    · have hA0 : Nat.card {c : Constraint A // qA c = j} = 0 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨c, hc⟩ ↦ hval (((hq_iff_A c).1 hc) ▸ validProf_of_constraint A pA c)⟩
      have hB0 : Nat.card {c : Constraint B // qB c = j} = 0 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨c, hc⟩ ↦ hval (((hq_iff_B c).1 hc) ▸ validProf_of_constraint B pB c)⟩
      rw [hA0, hB0]
  · intro i a j l hpa
    dsimp only [cParam]
    rcases hP : eQ.symm j with ⟨R, eqB, cls⟩
    have hq_iff : ∀ c : Constraint A, qA c = j ↔ profA c = ⟨R, (eqB, cls)⟩ := fun c ↦ by
      rw [← hP]; exact (eQ.eq_symm_apply).symm
    simp_rw [hq_iff]
    by_cases hval : validProf ⟨R, (eqB, cls)⟩
    · simp only [hval, dite_true]
      rw [card_hasLabel_constraints_of_profile A pA R eqB cls hval a l]
      let π : Setoid (Fin (σ.arity R)) := ⟨fun u v ↦ eqB u v = true, hval.1⟩
      let clsQ : Quotient π → Fin m := Quotient.lift cls hval.2
      by_cases hRl : l.rel = R
      · simp only [hRl, dite_true]
        by_cases hS : (hRl ▸ l.pos : Finset (Fin (σ.arity R))).Nonempty
        · simp only [hS, dite_true]
          split_ifs with hm
          · exact hexactCntAt _ R π (Quotient.mk π hS.choose) clsQ (.inl a) (rep i) rfl
              (hpa.trans (hrep i).symm)
          · rfl
        · simp only [hS, dite_false]
          congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
          exact hexactCntAt _ R π q clsQ (.inl a) (rep i) rfl (hpa.trans (hrep i).symm)
      · simp only [hRl, dite_false]
    · simp only [hval, dite_false]
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨c, hc, _⟩ ↦ hval (hc ▸ validProf_of_constraint A pA c)⟩
  · intro i b j l hpb
    dsimp only [cParam]
    rcases hP : eQ.symm j with ⟨R, eqB, cls⟩
    have hq_iff : ∀ c : Constraint B, qB c = j ↔ profB c = ⟨R, (eqB, cls)⟩ := fun c ↦ by
      rw [← hP]; exact (eQ.eq_symm_apply).symm
    simp_rw [hq_iff]
    by_cases hval : validProf ⟨R, (eqB, cls)⟩
    · simp only [hval, dite_true]
      rw [card_hasLabel_constraints_of_profile B pB R eqB cls hval b l]
      let π : Setoid (Fin (σ.arity R)) := ⟨fun u v ↦ eqB u v = true, hval.1⟩
      let clsQ : Quotient π → Fin m := Quotient.lift cls hval.2
      by_cases hRl : l.rel = R
      · simp only [hRl, dite_true]
        by_cases hS : (hRl ▸ l.pos : Finset (Fin (σ.arity R))).Nonempty
        · simp only [hS, dite_true]
          split_ifs with hm
          · exact hexactCntAt _ R π (Quotient.mk π hS.choose) clsQ (.inr b) (rep i) rfl
              (hpb.trans (hrep i).symm)
          · rfl
        · simp only [hS, dite_false]
          rw [hexactCnt _ R π clsQ rfl]
          congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
          exact hexactCntAt _ R π q clsQ (.inr b) (rep i) rfl (hpb.trans (hrep i).symm)
      · simp only [hRl, dite_false]
    · simp only [hval, dite_false]
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨c, hc, _⟩ ↦ hval (hc ▸ validProf_of_constraint B pB c)⟩
  · intro j c i l hq
    dsimp only [dParam]
    rcases hP : eQ.symm j with ⟨R, eqB, cls⟩
    have hEq : profA c = ⟨R, (eqB, cls)⟩ := by rw [← hP]; exact (eQ.eq_symm_apply).2 hq
    cases c with | mk Rc tc mc =>
    have hR : Rc = R := congrArg Sigma.fst hEq; subst hR
    have hp : (fun u v ↦ decide (tc u = tc v), fun u ↦ pA (tc u)) = (eqB, cls) :=
      eq_of_heq (Sigma.mk.inj hEq).2
    exact card_hasLabel_vertices_of_profile A pA sizeP (fun _ ↦ rfl) ⟨Rc, tc, mc⟩ Rc eqB cls rfl
      (fun u v ↦
        have h1 : decide (tc u = tc v) = eqB u v := congrFun (congrFun (congrArg Prod.fst hp) u) v
        (decide_eq_true_iff (p := tc u = tc v)).symm.trans (by rw [h1]))
      (fun u ↦ congrFun (congrArg Prod.snd hp) u) i l
  · intro j c i l hq
    dsimp only [dParam]
    rcases hP : eQ.symm j with ⟨R, eqB, cls⟩
    have hEq : profB c = ⟨R, (eqB, cls)⟩ := by rw [← hP]; exact (eQ.eq_symm_apply).2 hq
    cases c with | mk Rc tc mc =>
    have hR : Rc = R := congrArg Sigma.fst hEq; subst hR
    have hp : (fun u v ↦ decide (tc u = tc v), fun u ↦ pB (tc u)) = (eqB, cls) :=
      eq_of_heq (Sigma.mk.inj hEq).2
    exact card_hasLabel_vertices_of_profile B pB sizeP (fun k ↦ (hpCard_finset k).symm)
      ⟨Rc, tc, mc⟩ Rc eqB cls rfl
      (fun u v ↦
        have h1 : decide (tc u = tc v) = eqB u v := congrFun (congrFun (congrArg Prod.fst hp) u) v
        (decide_eq_true_iff (p := tc u = tc v)).symm.trans (by rw [h1]))
      (fun u ↦ congrFun (congrArg Prod.snd hp) u) i l

/-- **Theorem 2** (Butti–Dalmau, MFCS 2021): for finite relational structures `A` and `B` over a
finite relational signature `σ`, the following four conditions are equivalent:
1. `A` and `B` are fractionally isomorphic (`FracIso A B`);
2. `A` and `B` have the same iterated degree sequence (`SameIteratedDegreeSeq A B`);
3. `A` and `B` admit a common equitable partition (`HasCommonEquitablePartition A B`);
4. `homCount T A = homCount T B` for every finite `σ`-ftree `T`. -/
theorem theorem_2 {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    (A : RelStructure σ α) (B : RelStructure σ β) :
    List.TFAE [
      FracIso A B,
      SameIteratedDegreeSeq A B,
      HasCommonEquitablePartition A B,
      ∀ (N : ℕ) (T : RelStructure σ (Fin N)), IsFTree T → homCount T A = homCount T B
    ] := by
  tfae_have 1 → 2 := sameIteratedDegreeSeq_of_fracIso
  tfae_have 2 → 3 := hasCommonEquitablePartition_of_sameIteratedDegreeSeq
  tfae_have 3 → 4 := homCount_eq_of_hasCommonEquitablePartition
  tfae_have 4 → 3 := hasCommonEquitablePartition_of_homCount_ftree
  tfae_have 3 → 1 := fracIso_of_hasCommonEquitablePartition
  tfae_finish

/-- **Theorem 2 (graph case)** (Butti–Dalmau, MFCS 2021): for finite undirected graphs `A` and `B`
over `graphSignature`, all five characterizations of fractional isomorphism are equivalent,
including the matrix equation `X * adjMatrix A = adjMatrix B * X` for a doubly stochastic
matrix `X`. -/
theorem theorem_2_graph {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {A : RelStructure graphSignature α} {B : RelStructure graphSignature β}
    (hA : IsGraphStructure A) (hB : IsGraphStructure B) :
    List.TFAE [
      FracIso A B,
      SameIteratedDegreeSeq A B,
      HasCommonEquitablePartition A B,
      ∀ (N : ℕ) (T : RelStructure graphSignature (Fin N)),
        IsFTree T → homCount T A = homCount T B,
      ∃ X : Matrix β α ℝ, IsDoublyStochastic X ∧ X * adjMatrix A = adjMatrix B * X
    ] := by
  have h4 := theorem_2 A B
  tfae_have 1 ↔ 2 := h4.out 1 2
  tfae_have 2 ↔ 3 := h4.out 2 3
  tfae_have 3 ↔ 4 := h4.out 3 4
  tfae_have 1 ↔ 5 := fracIso_iff_exists_doublyStochastic_adjMatrix hA hB
  tfae_finish

end Papers.lipics_mfcs_2021_27
