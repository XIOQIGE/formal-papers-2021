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

public import Papers.lipics_mfcs_2021_27.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Factor Trees: Rooted Homomorphism Counts and Gluing Constructors

Establishes:
1. Rooted homomorphism counting `homAt` and invariance under relational isomorphism.
2. Fundamental ftree constructors (`singleVertexStructure`, `starRelStructure`, `glueAt`) and
   their tree preservation (`IsFTree`) and homomorphism factorization properties.
-/

public section

open scoped BigOperators

namespace Papers.lipics_mfcs_2021_27

universe u v w

/-! ### 1. Rooted Homomorphism Counts and Isomorphism Transport -/

/-- Number of homomorphisms `h : T → A` sending root `r` to `a`. -/
noncomputable def homAt {σ : RelSignature.{u}} {γ : Type*} {α : Type*}
    (T : RelStructure σ γ) (r : γ) (A : RelStructure σ α) (a : α) : ℕ :=
  Nat.card {h : RelHom T A // h r = a}

/-- Unfolding equation for `homAt`. -/
theorem homAt_eq_card {σ : RelSignature.{u}} {γ : Type*} {α : Type*}
    (T : RelStructure σ γ) (r : γ) (A : RelStructure σ α) (a : α) :
    homAt T r A a = Nat.card {h : RelHom T A // h r = a} := by rfl

/-- Total homomorphism count decomposes as the sum of rooted homomorphism counts over the
image of any vertex `r`. -/
theorem homCount_eq_sum_homAt {σ : RelSignature.{u}}
    {γ α : Type*} [Finite γ] [Fintype α]
    (T : RelStructure σ γ) (r : γ) (A : RelStructure σ α) :
    homCount T A = ∑ a : α, homAt T r A a := by
  classical
  cases nonempty_fintype γ
  have hfin : Finite (RelHom T A) :=
    Finite.of_injective (fun h : RelHom T A ↦ (h : γ → α))
      (fun h₁ h₂ heq ↦ by ext x; exact congrFun heq x)
  cases nonempty_fintype (RelHom T A)
  rw [homCount_eq_card]
  have e : RelHom T A ≃ Σ a : α, {h : RelHom T A // h r = a} :=
    { toFun := fun h ↦ ⟨h r, ⟨h, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨a, ⟨h, ha⟩⟩ ↦ by subst ha; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [homAt, Nat.card_eq_fintype_card]

/-- Transporting a relational structure along an equivalence of universes preserves `IsFTree` and
`homCount`. -/
noncomputable def relStructureMap {σ : RelSignature.{u}} {γ₁ γ₂ : Type*}
    (T : RelStructure σ γ₁) (e : γ₁ ≃ γ₂) : RelStructure σ γ₂ where
  rel R := by classical exact (T.rel R).image fun t ↦ e ∘ t

/-- Canonical isomorphism between `T` and `relStructureMap T e`. -/
noncomputable def relIsoMap {σ : RelSignature.{u}} {γ₁ γ₂ : Type*}
    (T : RelStructure σ γ₁) (e : γ₁ ≃ γ₂) : RelIso T (relStructureMap T e) where
  toEquiv := e
  map_rel_iff := fun {R t} ↦ by
    classical
    simp only [relStructureMap, Finset.mem_image]
    constructor
    · rintro ⟨t', ht', heq⟩
      have h : t' = t := funext fun i ↦ e.injective (congrFun heq i)
      exact h ▸ ht'
    · intro ht
      exact ⟨t, ht, rfl⟩

/-- Isomorphic structures have isomorphic factor graphs. -/
noncomputable def factorGraphIso {σ : RelSignature.{u}} {γ₁ γ₂ : Type*}
    {T₁ : RelStructure σ γ₁} {T₂ : RelStructure σ γ₂} (e : RelIso T₁ T₂) :
    factorGraph T₁ ≃g factorGraph T₂ where
  toEquiv := Equiv.sumCongr e.toEquiv
    { toFun := fun c ↦ ⟨c.rel, e.toEquiv ∘ c.tuple, e.map_rel_iff.2 c.mem⟩
      invFun := fun c ↦ ⟨c.rel, e.toEquiv.symm ∘ c.tuple, by
        have hcomp : e.toEquiv ∘ (e.toEquiv.symm ∘ c.tuple) = c.tuple :=
          funext fun i ↦ e.toEquiv.apply_symm_apply (c.tuple i)
        exact e.map_rel_iff.1 (hcomp.symm ▸ c.mem)⟩
      left_inv := fun c ↦ by
        ext
        · rfl
        · exact heq_of_eq (funext fun i ↦ e.toEquiv.symm_apply_apply (c.tuple i))
      right_inv := fun c ↦ by
        ext
        · rfl
        · exact heq_of_eq (funext fun i ↦ e.toEquiv.apply_symm_apply (c.tuple i)) }
  map_rel_iff' := fun {x y} ↦ by
    cases x <;> cases y
    · simp only [Equiv.sumCongr_apply, Sum.map_inl]
      exact ⟨fun h ↦ (not_factorGraph_adj_inl_inl T₂ _ _ h).elim,
        fun h ↦ (not_factorGraph_adj_inl_inl T₁ _ _ h).elim⟩
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        factorGraph_adj_inl_inr]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, e.toEquiv.injective hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, congrArg e.toEquiv hi⟩
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        factorGraph_adj_inr_inl]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, e.toEquiv.injective hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, congrArg e.toEquiv hi⟩
    · simp only [Equiv.sumCongr_apply, Sum.map_inr]
      exact ⟨fun h ↦ (not_factorGraph_adj_inr_inr T₂ _ _ h).elim,
        fun h ↦ (not_factorGraph_adj_inr_inr T₁ _ _ h).elim⟩

/-- `IsFTree` is invariant under relational isomorphism. -/
theorem isFTree_iff_of_relIso {σ : RelSignature.{u}} {γ₁ γ₂ : Type*}
    {T₁ : RelStructure σ γ₁} {T₂ : RelStructure σ γ₂} (e : RelIso T₁ T₂) :
    IsFTree T₁ ↔ IsFTree T₂ := by
  rw [isFTree_iff, isFTree_iff]
  exact (factorGraphIso e).isTree_iff

/-- `homCount` is invariant under relational isomorphism of the source structure. -/
theorem homCount_eq_of_relIso {σ : RelSignature.{u}} {γ₁ γ₂ α : Type*}
    {T₁ : RelStructure σ γ₁} {T₂ : RelStructure σ γ₂}
    (e : RelIso T₁ T₂) (A : RelStructure σ α) :
    homCount T₁ A = homCount T₂ A := by
  rw [homCount_eq_card, homCount_eq_card]
  refine Nat.card_congr
    { toFun := fun h ↦
        ⟨h ∘ e.toEquiv.symm, fun {R t} ht ↦ by
          have ht' : e.toEquiv.symm ∘ t ∈ T₁.rel R := by
            have hcomp : e.toEquiv ∘ (e.toEquiv.symm ∘ t) = t :=
              funext fun i ↦ e.toEquiv.apply_symm_apply (t i)
            exact e.map_rel_iff.1 (hcomp.symm ▸ ht)
          exact h.map_rel ht'⟩
      invFun := fun h ↦
        ⟨h ∘ e.toEquiv, fun {R t} ht ↦ h.map_rel (e.map_rel_iff.2 ht)⟩
      left_inv := fun h ↦ by
        ext x; exact congrArg h (e.toEquiv.symm_apply_apply x)
      right_inv := fun h ↦ by
        ext x; exact congrArg h (e.toEquiv.apply_symm_apply x) }

/-- `homAt` is invariant under relational isomorphism preserving the root. -/
theorem homAt_eq_of_relIso {σ : RelSignature.{u}} {γ₁ γ₂ α : Type*}
    {T₁ : RelStructure σ γ₁} {T₂ : RelStructure σ γ₂}
    (e : RelIso T₁ T₂) (r : γ₁) (A : RelStructure σ α) (a : α) :
    homAt T₁ r A a = homAt T₂ (e.toEquiv r) A a := by
  rw [homAt, homAt]
  refine Nat.card_congr
    { toFun := fun ⟨h, hr⟩ ↦
        ⟨⟨h ∘ e.toEquiv.symm, fun {R t} ht ↦ by
          have ht' : e.toEquiv.symm ∘ t ∈ T₁.rel R := by
            have hcomp : e.toEquiv ∘ (e.toEquiv.symm ∘ t) = t :=
              funext fun i ↦ e.toEquiv.apply_symm_apply (t i)
            exact e.map_rel_iff.1 (hcomp.symm ▸ ht)
          exact h.map_rel ht'⟩, by
          change h (e.toEquiv.symm (e.toEquiv r)) = a
          rw [e.toEquiv.symm_apply_apply]; exact hr⟩
      invFun := fun ⟨h, hr⟩ ↦
        ⟨⟨h ∘ e.toEquiv, fun {R t} ht ↦ h.map_rel (e.map_rel_iff.2 ht)⟩, hr⟩
      left_inv := fun ⟨h, _⟩ ↦ by
        apply Subtype.ext; ext x; exact congrArg h (e.toEquiv.symm_apply_apply x)
      right_inv := fun ⟨h, _⟩ ↦ by
        apply Subtype.ext; ext x; exact congrArg h (e.toEquiv.apply_symm_apply x) }

/-- Equal homomorphism counts from all `Fin N`-indexed ftrees implies equal homomorphism counts
from all finite ftrees on arbitrary finite carrier types. -/
theorem homCount_eq_of_forall_fin_ftree {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} {A : RelStructure σ α} {B : RelStructure σ β}
    (h : ∀ (N : ℕ) (T : RelStructure σ (Fin N)), IsFTree T → homCount T A = homCount T B)
    {γ : Type*} [Finite γ] (T : RelStructure σ γ) (hT : IsFTree T) :
    homCount T A = homCount T B := by
  cases nonempty_fintype γ
  let e := Fintype.equivFin γ
  let T' := relStructureMap T e
  have hT' : IsFTree T' := (isFTree_iff_of_relIso (relIsoMap T e)).1 hT
  rw [homCount_eq_of_relIso (relIsoMap T e) A, homCount_eq_of_relIso (relIsoMap T e) B]
  exact h (Fintype.card γ) T' hT'

/-! ### 2. Fundamental Ftree Constructors: Single Vertex, Star, and Vertex Gluing -/

/-- The single-vertex structure with no constraints. -/
def singleVertexStructure (σ : RelSignature.{u}) : RelStructure σ PUnit where
  rel _ := ∅

/-- `singleVertexStructure σ` is an ftree. -/
theorem isFTree_singleVertexStructure (σ : RelSignature.{u}) :
    IsFTree (singleVertexStructure σ) := by
  rw [isFTree_iff]
  have hsub : Subsingleton (PUnit ⊕ Constraint (singleVertexStructure σ)) :=
    ⟨fun x y ↦ by
      rcases x with ⟨⟩ | c
      · rcases y with ⟨⟩ | c
        · rfl
        · exact (Finset.notMem_empty _ c.mem).elim
      · exact (Finset.notMem_empty _ c.mem).elim⟩
  refine ⟨{ preconnected := fun x y ↦ by rw [hsub.elim x y], nonempty := ⟨.inl PUnit.unit⟩ },
    fun u p hp ↦ ?_⟩
  have h1 := p.adj_snd hp.not_nil
  exact h1.ne (hsub.elim u p.snd)

/-- Every vertex of `A` admits a unique rooted homomorphism from `singleVertexStructure σ`. -/
theorem homAt_singleVertexStructure {σ : RelSignature.{u}} {α : Type*}
    (A : RelStructure σ α) (a : α) :
    homAt (singleVertexStructure σ) PUnit.unit A a = 1 := by
  rw [homAt]
  have e : {h : RelHom (singleVertexStructure σ) A // h PUnit.unit = a} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨⟨fun _ ↦ a, fun {_ _} ht ↦ (Finset.notMem_empty _ ht).elim⟩, rfl⟩
      left_inv := fun ⟨h, hr⟩ ↦ by
        apply Subtype.ext; ext ⟨⟩; exact hr.symm
      right_inv := fun ⟨⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]

/-- Star ftree for a relation `R` and equivalence relation `π` on `Fin (σ.arity R)`:
its vertices are `Quotient π` and its unique constraint is `R(Quotient.mk π)`. -/
noncomputable def starRelStructure (σ : RelSignature.{u})
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) : RelStructure σ (Quotient π) where
  rel R' := if h : R' = R then {h.symm ▸ (fun i : Fin (σ.arity R) ↦ Quotient.mk π i)} else ∅

/-- Membership characterization for `starRelStructure`. -/
theorem mem_starRelStructure_rel_iff (σ : RelSignature.{u})
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) (R' : σ.Rel)
    (t : Fin (σ.arity R') → Quotient π) :
    t ∈ (starRelStructure σ R π).rel R' ↔
      ∃ h : R' = R, t = (h.symm ▸ (fun i : Fin (σ.arity R) ↦ Quotient.mk π i)) := by
  simp only [starRelStructure]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `starRelStructure σ R π` is an ftree. -/
theorem isFTree_starRelStructure (σ : RelSignature.{u})
    (R : σ.Rel) (π : Setoid (Fin (σ.arity R))) :
    IsFTree (starRelStructure σ R π) := by
  classical
  rw [isFTree_iff]
  let c₀ : Constraint (starRelStructure σ R π) :=
    ⟨R, fun i ↦ Quotient.mk π i, by simp [starRelStructure]⟩
  have hc_uniq : ∀ c : Constraint (starRelStructure σ R π), c = c₀ := by
    intro ⟨R', t, ht⟩
    simp only [starRelStructure] at ht
    split_ifs at ht with hR
    · subst hR
      simp only [Finset.mem_singleton] at ht
      ext
      · rfl
      · exact heq_of_eq ht
    · exact (Finset.notMem_empty _ ht).elim
  have hadj_c₀ : ∀ q : Quotient π, (factorGraph (starRelStructure σ R π)).Adj (.inl q) (.inr c₀) :=
    fun q ↦ by
      refine Quotient.inductionOn q fun i ↦ ?_
      rw [factorGraph_adj_inl_inr]
      exact ⟨i, rfl⟩
  have hconn : (factorGraph (starRelStructure σ R π)).Connected :=
    { preconnected := fun x y ↦ by
        have hreach : ∀ z, (factorGraph (starRelStructure σ R π)).Reachable z (.inr c₀) := by
          rintro (q | c)
          · exact (hadj_c₀ q).reachable
          · rw [hc_uniq c]
        exact (hreach x).trans (hreach y).symm
      nonempty := ⟨.inr c₀⟩ }
  refine ⟨hconn, fun u p hp ↦ ?_⟩
  cases u with
  | inl q =>
    have h1 := p.adj_snd hp.not_nil
    have h2 := p.adj_penultimate hp.not_nil
    have hne := hp.snd_ne_penultimate
    cases hs : p.snd with
    | inl q' =>
      rw [hs] at h1
      exact not_factorGraph_adj_inl_inl _ _ _ h1
    | inr c₁ =>
      cases hpen : p.penultimate with
      | inl q' =>
        rw [hpen] at h2
        exact not_factorGraph_adj_inl_inl _ _ _ h2.symm
      | inr c₂ =>
        rw [hs, hpen] at hne
        exact hne (congrArg Sum.inr ((hc_uniq c₁).trans (hc_uniq c₂).symm))
  | inr c =>
    have hlen : 3 ≤ p.length := hp.three_le_length
    have h1 := p.adj_snd hp.not_nil
    have hadj12 : (factorGraph (starRelStructure σ R π)).Adj (p.getVert 1) (p.getVert 2) :=
      p.adj_getVert_succ (by omega)
    have hsnd : p.getVert 1 = p.snd := by
      cases p with
      | nil => exact (hp.ne_nil rfl).elim
      | cons _ _ => rfl
    rw [hsnd] at hadj12
    cases hs : p.snd with
    | inr c' =>
      rw [hs] at h1
      exact not_factorGraph_adj_inr_inr _ _ _ h1
    | inl q =>
      rw [hs] at hadj12
      cases hg2 : p.getVert 2 with
      | inl q' =>
        rw [hg2] at hadj12
        exact not_factorGraph_adj_inl_inl _ _ _ hadj12
      | inr c₂ =>
        have hnodup : p.support.tail.Nodup := hp.support_nodup
        have hlt1 : 1 < p.support.tail.length := by
          rw [List.length_tail, p.length_support]; omega
        have hlt2 : p.length - 1 < p.support.tail.length := by
          rw [List.length_tail, p.length_support]; omega
        have hne_idx : (1 : ℕ) ≠ p.length - 1 := by omega
        have hne_val : p.support.tail[1]'hlt1 ≠ p.support.tail[p.length - 1]'hlt2 :=
          fun heq ↦ hne_idx ((List.Nodup.getElem_inj_iff hnodup).1 heq)
        have hv1 : p.support.tail[1]'hlt1 = p.getVert 2 := by
          rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
        have hv2 : p.support.tail[p.length - 1]'hlt2 = Sum.inr c := by
          rw [List.getElem_tail]
          have hidx : p.length - 1 + 1 = p.length := by omega
          simp only [hidx]
          rw [← SimpleGraph.Walk.getVert_eq_support_getElem p le_rfl,
            SimpleGraph.Walk.getVert_length]
        rw [hv1, hv2, hg2] at hne_val
        exact hne_val (congrArg Sum.inr ((hc_uniq c₂).trans (hc_uniq c).symm))

/-- Gluing two trees along a single cut vertex produces a tree. -/
theorem isTree_of_cutVertex_union {V : Type*} {G : SimpleGraph V}
    (w₀ : V) (S₁ S₂ : Set V)
    (hcover : ∀ v : V, v ∈ S₁ ∨ v ∈ S₂)
    (hw₁ : w₀ ∈ S₁) (hw₂ : w₀ ∈ S₂)
    (hno_cross : ∀ u v : V, G.Adj u v → u ∈ S₁ → v ∈ S₂ → u = w₀ ∨ v = w₀)
    (hT₁ : (G.induce S₁).IsTree) (hT₂ : (G.induce S₂).IsTree) :
    G.IsTree := by
  classical
  have hreach_w₀ : ∀ v : V, G.Reachable v w₀ := fun v ↦ by
    rcases hcover v with hv₁ | hv₂
    · exact (hT₁.connected ⟨v, hv₁⟩ ⟨w₀, hw₁⟩).map (SimpleGraph.Embedding.induce S₁).toHom
    · exact (hT₂.connected ⟨v, hv₂⟩ ⟨w₀, hw₂⟩).map (SimpleGraph.Embedding.induce S₂).toHom
  have hconn : G.Connected :=
    { preconnected := fun u v ↦ (hreach_w₀ u).trans (hreach_w₀ v).symm
      nonempty := ⟨w₀⟩ }
  refine ⟨hconn, fun u p hp ↦ ?_⟩
  have hmap_ind : ∀ (S : Set V) {a b : V} (w : G.Walk a b) (hw : ∀ v ∈ w.support, v ∈ S),
      (w.induce S hw).map (SimpleGraph.Embedding.induce S).toHom = w := by
    intro S a b w
    induction w with
    | nil => intro _; rfl
    | cons _ _ ih => intro hw; simp [ih]
  by_cases hall₁ : ∀ v ∈ p.support, v ∈ S₁
  · let p₁ : (G.induce S₁).Walk ⟨u, hall₁ u p.start_mem_support⟩
        ⟨u, hall₁ u p.start_mem_support⟩ :=
      p.induce S₁ hall₁
    have hp₁ : p₁.IsCycle := by
      have hmap : p₁.map (SimpleGraph.Embedding.induce S₁).toHom = p := hmap_ind S₁ p hall₁
      rw [← hmap] at hp
      exact hp.of_map
    exact hT₁.isAcyclic p₁ hp₁
  · by_cases hall₂ : ∀ v ∈ p.support, v ∈ S₂
    · let p₂ : (G.induce S₂).Walk ⟨u, hall₂ u p.start_mem_support⟩
          ⟨u, hall₂ u p.start_mem_support⟩ :=
        p.induce S₂ hall₂
      have hp₂ : p₂.IsCycle := by
        have hmap : p₂.map (SimpleGraph.Embedding.induce S₂).toHom = p := hmap_ind S₂ p hall₂
        rw [← hmap] at hp
        exact hp.of_map
      exact hT₂.isAcyclic p₂ hp₂
    · push Not at hall₁ hall₂
      obtain ⟨y, hy_mem, hy_not₁⟩ := hall₁
      obtain ⟨x, hx_mem, hx_not₂⟩ := hall₂
      have hx₁ : x ∈ S₁ := (hcover x).resolve_right hx_not₂
      have hy₂ : y ∈ S₂ := (hcover y).resolve_left hy_not₁
      have hx_ne : x ≠ w₀ := fun h ↦ hx_not₂ (h ▸ hw₂)
      have hy_ne : y ≠ w₀ := fun h ↦ hy_not₁ (h ▸ hw₁)
      -- Rotate the cycle `p` to start at `x`.
      let q : G.Walk x x := p.rotate x hx_mem
      have hq : q.IsCycle := hp.rotate hx_mem
      have hy_q : y ∈ q.support := (SimpleGraph.Walk.mem_support_rotate_iff p x hx_mem).2 hy_mem
      -- Find an index `k` with `q.getVert k = y`.
      obtain ⟨k, hk_le, hqk⟩ : ∃ k ≤ q.length, q.getVert k = y := by
        rcases List.getElem_of_mem hy_q with ⟨k, hk_lt, hk_eq⟩
        rw [q.length_support] at hk_lt
        refine ⟨k, Nat.lt_succ_iff.1 hk_lt, ?_⟩
        rw [SimpleGraph.Walk.getVert_eq_support_getElem q (Nat.lt_succ_iff.1 hk_lt)]
        exact hk_eq
      -- Any walk from `S₁ \ {w₀}` to `S₂ \ {w₀}` hits `w₀` strictly between its endpoints.
      have hex_cross₁ : ∀ m ≤ q.length, q.getVert m ∈ S₂ → q.getVert m ≠ w₀ →
          ∃ i < m, 0 < i ∧ q.getVert i = w₀ := by
        intro m
        induction m with
        | zero =>
          intro _ hm₂ _
          rw [SimpleGraph.Walk.getVert_zero] at hm₂
          exact (hx_not₂ hm₂).elim
        | succ m ih =>
          intro hm_le hm₂ hm_ne
          by_cases hprev : q.getVert m ∈ S₂
          · by_cases hpw : q.getVert m = w₀
            · have hm_pos : 0 < m := by
                by_contra h0
                have hm0 : m = 0 := by omega
                subst hm0
                rw [SimpleGraph.Walk.getVert_zero] at hpw
                exact hx_ne hpw
              exact ⟨m, Nat.lt_succ_self m, hm_pos, hpw⟩
            · obtain ⟨i, him, hip, hiw⟩ := ih (by omega) hprev hpw
              exact ⟨i, Nat.lt_succ_of_lt him, hip, hiw⟩
          · have hprev₁ : q.getVert m ∈ S₁ := (hcover _).resolve_right hprev
            have hadj := q.adj_getVert_succ (by omega : m < q.length)
            rcases hno_cross _ _ hadj hprev₁ hm₂ with hmw | hm1w
            · exact (hprev (hmw ▸ hw₂)).elim
            · exact (hm_ne hm1w).elim
      have hex_cross₂ : ∀ d, k + d ≤ q.length → q.getVert (k + d) ∈ S₁ →
          q.getVert (k + d) ≠ w₀ →
          ∃ j, k < j ∧ j < k + d ∧ q.getVert j = w₀ := by
        intro d
        induction d with
        | zero =>
          intro _ hk₁ _
          rw [Nat.add_zero, hqk] at hk₁
          exact (hy_not₁ hk₁).elim
        | succ d ih =>
          intro hkd_le hkd₁ hkd_ne
          by_cases hprev : q.getVert (k + d) ∈ S₁
          · by_cases hpw : q.getVert (k + d) = w₀
            · have hd_pos : 0 < d := by
                by_contra h0
                have hd0 : d = 0 := by omega
                subst hd0
                rw [Nat.add_zero, hqk] at hpw
                exact hy_ne hpw
              exact ⟨k + d, by omega, by omega, hpw⟩
            · obtain ⟨j, hkj, hjkd, hjw⟩ := ih (by omega) hprev hpw
              exact ⟨j, hkj, by omega, hjw⟩
          · have hprev₂ : q.getVert (k + d) ∈ S₂ := (hcover _).resolve_left hprev
            have hadj := (q.adj_getVert_succ (by omega : k + d < q.length)).symm
            rcases hno_cross _ _ hadj hkd₁ hprev₂ with h1w | h2w
            · exact (hkd_ne h1w).elim
            · exact (hprev (h2w ▸ hw₁)).elim
      obtain ⟨i, hik, hi_pos, hiw⟩ := hex_cross₁ k hk_le (hqk ▸ hy₂) (hqk ▸ hy_ne)
      have hql_eq : k + (q.length - k) = q.length := Nat.add_sub_of_le hk_le
      have hql₁ : q.getVert (k + (q.length - k)) ∈ S₁ := by
        rw [hql_eq, SimpleGraph.Walk.getVert_length]; exact hx₁
      have hql_ne : q.getVert (k + (q.length - k)) ≠ w₀ := by
        rw [hql_eq, SimpleGraph.Walk.getVert_length]; exact hx_ne
      obtain ⟨j, hkj, hj_lt, hjw⟩ := hex_cross₂ (q.length - k) (le_of_eq hql_eq) hql₁ hql_ne
      rw [hql_eq] at hj_lt
      -- `i - 1 < j - 1` give two distinct indices in `q.support.tail` both equal to `w₀`.
      have hnodup : q.support.tail.Nodup := hq.support_nodup
      have hi_lt' : i - 1 < q.support.tail.length := by
        rw [List.length_tail, q.length_support]; omega
      have hj_lt' : j - 1 < q.support.tail.length := by
        rw [List.length_tail, q.length_support]; omega
      have hvi : q.support.tail[i - 1]'hi_lt' = w₀ := by
        rw [List.getElem_tail]
        have hi1 : i - 1 + 1 = i := by omega
        simp only [hi1]
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
        exact hiw
      have hvj : q.support.tail[j - 1]'hj_lt' = w₀ := by
        rw [List.getElem_tail]
        have hj1 : j - 1 + 1 = j := by omega
        simp only [hj1]
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
        exact hjw
      have heq_idx : i - 1 = j - 1 :=
        (List.Nodup.getElem_inj_iff hnodup).1 (hvi.trans hvj.symm)
      omega

/-- Gluing two relational structures `T₁` and `T₂` at vertices `v₁ : γ₁` and `v₂ : γ₂`. -/
noncomputable def glueAt {σ : RelSignature.{u}} {γ₁ γ₂ : Type*}
    (T₁ : RelStructure σ γ₁) (v₁ : γ₁) (T₂ : RelStructure σ γ₂) (v₂ : γ₂) :
    RelStructure σ (γ₁ ⊕ {y : γ₂ // y ≠ v₂}) where
  rel R := by
    classical
    let ι₁ : γ₁ → γ₁ ⊕ {y : γ₂ // y ≠ v₂} := Sum.inl
    let ι₂ : γ₂ → γ₁ ⊕ {y : γ₂ // y ≠ v₂} :=
      fun y ↦ if h : y = v₂ then Sum.inl v₁ else Sum.inr ⟨y, h⟩
    exact ((T₁.rel R).image fun t ↦ ι₁ ∘ t) ∪ ((T₂.rel R).image fun t ↦ ι₂ ∘ t)

/-- Membership characterization for relations in `glueAt T₁ v₁ T₂ v₂`. -/
theorem mem_glueAt_rel_iff {σ : RelSignature.{u}} {γ₁ γ₂ : Type*}
    (T₁ : RelStructure σ γ₁) (v₁ : γ₁) (T₂ : RelStructure σ γ₂) (v₂ : γ₂)
    (R : σ.Rel) (t : Fin (σ.arity R) → γ₁ ⊕ {y : γ₂ // y ≠ v₂}) :
    t ∈ (glueAt T₁ v₁ T₂ v₂).rel R ↔
      (∃ t₁ ∈ T₁.rel R, Sum.inl ∘ t₁ = t) ∨
      (∃ t₂ ∈ T₂.rel R, (fun y ↦ @dite _ (y = v₂) (Classical.dec _)
        (fun _ ↦ Sum.inl v₁) (fun h ↦ Sum.inr ⟨y, h⟩)) ∘ t₂ = t) := by
  classical
  simp [glueAt]

/-- Gluing two ftrees at a single vertex yields an ftree. -/
theorem isFTree_glueAt {σ : RelSignature.{u}} {γ₁ γ₂ : Type*}
    {T₁ : RelStructure σ γ₁} {T₂ : RelStructure σ γ₂}
    (hT₁ : IsFTree T₁) (v₁ : γ₁) (hT₂ : IsFTree T₂) (v₂ : γ₂) :
    IsFTree (glueAt T₁ v₁ T₂ v₂) := by
  classical
  rw [isFTree_iff] at hT₁ hT₂ ⊢
  let γG := γ₁ ⊕ {y : γ₂ // y ≠ v₂}
  let TG := glueAt T₁ v₁ T₂ v₂
  let ι₁ : γ₁ → γG := Sum.inl
  let ι₂ : γ₂ → γG :=
    fun y ↦ @dite _ (y = v₂) (Classical.dec _) (fun _ ↦ Sum.inl v₁) (fun h ↦ Sum.inr ⟨y, h⟩)
  have hι₁_inj : Function.Injective ι₁ := fun _ _ h ↦ Sum.inl.inj h
  have hι₂_inj : Function.Injective ι₂ := by
    intro y₁ y₂ h
    dsimp only [ι₂] at h
    by_cases h1 : y₁ = v₂ <;> by_cases h2 : y₂ = v₂
    · exact h1.trans h2.symm
    · simp only [h1, h2, dite_true, dite_false] at h; cases h
    · simp only [h1, h2, dite_true, dite_false] at h; cases h
    · simp only [h1, h2, dite_false] at h
      exact congrArg Subtype.val (Sum.inr.inj h)
  have hmem_TG : ∀ R t, t ∈ TG.rel R ↔
      (∃ t₁ ∈ T₁.rel R, ι₁ ∘ t₁ = t) ∨ (∃ t₂ ∈ T₂.rel R, ι₂ ∘ t₂ = t) :=
    fun R t ↦ mem_glueAt_rel_iff T₁ v₁ T₂ v₂ R t
  let isFrom₁ : Constraint TG → Prop := fun c ↦ ∃ t₁ ∈ T₁.rel c.rel, ι₁ ∘ t₁ = c.tuple
  let w₀ : γG ⊕ Constraint TG := .inl (.inl v₁)
  let S₁ : Set (γG ⊕ Constraint TG) :=
    {z | (∃ x : γ₁, z = .inl (.inl x)) ∨ (∃ c : Constraint TG, z = .inr c ∧ isFrom₁ c)}
  let S₂ : Set (γG ⊕ Constraint TG) :=
    {z | z = w₀ ∨ (∃ y : {y : γ₂ // y ≠ v₂}, z = .inl (.inr y)) ∨
      (∃ c : Constraint TG, z = .inr c ∧ ¬isFrom₁ c)}
  have hcover : ∀ z, z ∈ S₁ ∨ z ∈ S₂ := by
    rintro ((x | y) | c)
    · exact .inl (.inl ⟨x, rfl⟩)
    · exact .inr (.inr (.inl ⟨y, rfl⟩))
    · by_cases h1 : isFrom₁ c
      · exact .inl (.inr ⟨c, rfl, h1⟩)
      · exact .inr (.inr (.inr ⟨c, rfl, h1⟩))
  have hw₁ : w₀ ∈ S₁ := .inl ⟨v₁, rfl⟩
  have hw₂ : w₀ ∈ S₂ := .inl rfl
  have hno_cross : ∀ u v, (factorGraph TG).Adj u v → u ∈ S₁ → v ∈ S₂ → u = w₀ ∨ v = w₀ := by
    intro u v hadj hu hv
    by_cases huw : u = w₀
    · exact .inl huw
    · by_cases hvw : v = w₀
      · exact .inr hvw
      · exfalso
        rcases hu with ⟨x, rfl⟩ | ⟨c, rfl, hc1⟩
        · rcases hv with hv0 | ⟨y, rfl⟩ | ⟨c, rfl, hnc⟩
          · exact hvw hv0
          · exact not_factorGraph_adj_inl_inl TG _ _ hadj
          · rw [factorGraph_adj_inl_inr] at hadj
            obtain ⟨i, hi⟩ := hadj
            rcases (hmem_TG c.rel c.tuple).1 c.mem with h1 | ⟨t₂, _, ht₂⟩
            · exact hnc h1
            · rw [← ht₂] at hi
              dsimp only [Function.comp_apply, ι₂] at hi
              split_ifs at hi with htv
              exact huw (congrArg Sum.inl hi.symm)
        · rcases hv with hv0 | ⟨y, rfl⟩ | ⟨c', rfl, _⟩
          · exact hvw hv0
          · rw [factorGraph_adj_inr_inl] at hadj
            obtain ⟨i, hi⟩ := hadj
            rcases hc1 with ⟨t₁, _, ht₁⟩
            rw [← ht₁] at hi
            cases hi
          · exact not_factorGraph_adj_inr_inr TG _ _ hadj
  -- Show `(factorGraph TG).induce S₁ ≃g factorGraph T₁`.
  have hT₁_ind : ((factorGraph TG).induce S₁).IsTree := by
    let iso₁ : factorGraph T₁ ≃g (factorGraph TG).induce S₁ :=
      { toFun := fun z ↦ match z with
          | .inl x => ⟨.inl (.inl x), .inl ⟨x, rfl⟩⟩
          | .inr c => ⟨.inr ⟨c.rel, ι₁ ∘ c.tuple,
              (hmem_TG c.rel (ι₁ ∘ c.tuple)).2 (.inl ⟨c.tuple, c.mem, rfl⟩)⟩,
              .inr ⟨_, rfl, ⟨c.tuple, c.mem, rfl⟩⟩⟩
        invFun := fun ⟨z, hz⟩ ↦ match z, hz with
          | .inl (.inl x), _ => .inl x
          | .inl (.inr _), h => by
              exfalso
              rcases h with ⟨_, hx⟩ | ⟨_, hc, _⟩
              · cases hx
              · cases hc
          | .inr c, h =>
              have h1 : isFrom₁ c := by
                rcases h with ⟨_, hx⟩ | ⟨c', hc', hc1⟩
                · cases hx
                · cases Sum.inr.inj hc'; exact hc1
              .inr ⟨c.rel, h1.choose, h1.choose_spec.1⟩
        left_inv := fun z ↦ by
          cases z with
          | inl x => rfl
          | inr c =>
            dsimp only
            apply congrArg Sum.inr
            ext
            · rfl
            · refine heq_of_eq (funext fun i ↦ hι₁_inj ?_)
              exact congrFun (Exists.choose_spec (⟨c.tuple, c.mem, rfl⟩ :
                ∃ t₁ ∈ T₁.rel c.rel, ι₁ ∘ t₁ = ι₁ ∘ c.tuple)).2 i
        right_inv := fun ⟨z, hz⟩ ↦ by
          rcases z with (x | y) | c
          · rfl
          · exfalso
            rcases hz with ⟨_, hx⟩ | ⟨_, hc, _⟩
            · cases hx
            · cases hc
          · apply Subtype.ext
            dsimp only
            apply congrArg Sum.inr
            have h1 : isFrom₁ c := by
              rcases hz with ⟨_, hx⟩ | ⟨c', hc', hc1⟩
              · cases hx
              · cases Sum.inr.inj hc'; exact hc1
            ext
            · rfl
            · exact heq_of_eq h1.choose_spec.2
        map_rel_iff' := fun {x y} ↦ by
          cases x <;> cases y
          · simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk]
            exact ⟨fun h ↦ (not_factorGraph_adj_inl_inl TG _ _ h).elim,
              fun h ↦ (not_factorGraph_adj_inl_inl T₁ _ _ h).elim⟩
          · simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk, factorGraph_adj_inl_inr]
            constructor
            · rintro ⟨i, hi⟩; exact ⟨i, hι₁_inj hi⟩
            · rintro ⟨i, hi⟩; exact ⟨i, congrArg ι₁ hi⟩
          · simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk, factorGraph_adj_inr_inl]
            constructor
            · rintro ⟨i, hi⟩; exact ⟨i, hι₁_inj hi⟩
            · rintro ⟨i, hi⟩; exact ⟨i, congrArg ι₁ hi⟩
          · simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk]
            exact ⟨fun h ↦ (not_factorGraph_adj_inr_inr TG _ _ h).elim,
              fun h ↦ (not_factorGraph_adj_inr_inr T₁ _ _ h).elim⟩ }
    exact iso₁.isTree_iff.1 hT₁
  -- Show `(factorGraph TG).induce S₂` embeds into `factorGraph T₂` with image missing only
  -- constant-`v₂` leaves (so it is connected and acyclic, hence a tree).
  have hT₂_ind : ((factorGraph TG).induce S₂).IsTree := by
    have hfrom2 : ∀ c : Constraint TG, (Sum.inr c : γG ⊕ Constraint TG) ∈ S₂ →
        ∃ t₂ ∈ T₂.rel c.rel, ι₂ ∘ t₂ = c.tuple := by
      intro c hc
      rcases (hmem_TG c.rel c.tuple).1 c.mem with h1 | h2
      · exfalso
        rcases hc with h0 | ⟨_, hy⟩ | ⟨c', hc', hnc⟩
        · dsimp only [w₀] at h0; cases h0
        · cases hy
        · cases Sum.inr.inj hc'; exact hnc h1
      · exact h2
    let map₂ : ↥S₂ → γ₂ ⊕ Constraint T₂ := fun ⟨z, hz⟩ ↦
      match z, hz with
      | .inl (.inl _), _ => .inl v₂
      | .inl (.inr y), _ => .inl y.1
      | .inr c, h =>
          let h2 := hfrom2 c h
          .inr ⟨c.rel, h2.choose, h2.choose_spec.1⟩
    have hmap₂_inj : Function.Injective map₂ := by
      rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
      apply Subtype.ext
      rcases z₁ with (x₁ | y₁) | c₁ <;> rcases z₂ with (x₂ | y₂) | c₂
      · have hx1 : Sum.inl (Sum.inl x₁ : γG) = w₀ := by
          rcases hz₁ with h0 | ⟨_, hy⟩ | ⟨_, hc, _⟩
          · exact h0
          · cases hy
          · cases hc
        have hx2 : Sum.inl (Sum.inl x₂ : γG) = w₀ := by
          rcases hz₂ with h0 | ⟨_, hy⟩ | ⟨_, hc, _⟩
          · exact h0
          · cases hy
          · cases hc
        exact hx1.trans hx2.symm
      · exfalso
        exact y₂.2 (Sum.inl.inj heq).symm
      · cases heq
      · exfalso
        exact y₁.2 (Sum.inl.inj heq)
      · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Sum.inl.inj heq))
      · cases heq
      · cases heq
      · cases heq
      · dsimp only [map₂] at heq
        have hc : c₁ = c₂ := by
          have h2₁ := hfrom2 c₁ hz₁
          have h2₂ := hfrom2 c₂ hz₂
          have hci := Sum.inr.inj heq
          have hrel : c₁.rel = c₂.rel := congrArg (fun c : Constraint T₂ ↦ c.rel) hci
          ext
          · exact hrel
          · cases c₁ with | mk R₁ t₁ m₁ =>
            cases c₂ with | mk R₂ t₂ m₂ =>
            dsimp only at hrel
            subst hrel
            have ht : h2₁.choose = h2₂.choose := by injection hci
            exact heq_of_eq (h2₁.choose_spec.2.symm.trans (congrArg (ι₂ ∘ ·) ht |>.trans
              h2₂.choose_spec.2))
        exact congrArg Sum.inr hc
    have hmap₂_adj : ∀ u v : ↥S₂,
        ((factorGraph TG).induce S₂).Adj u v ↔ (factorGraph T₂).Adj (map₂ u) (map₂ v) := by
      rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
      simp only [SimpleGraph.induce_adj]
      rcases z₁ with (x₁ | y₁) | c₁ <;> rcases z₂ with (x₂ | y₂) | c₂
      · exact ⟨fun h ↦ (not_factorGraph_adj_inl_inl TG _ _ h).elim,
          fun h ↦ (not_factorGraph_adj_inl_inl T₂ _ _ h).elim⟩
      · exact ⟨fun h ↦ (not_factorGraph_adj_inl_inl TG _ _ h).elim,
          fun h ↦ (not_factorGraph_adj_inl_inl T₂ _ _ h).elim⟩
      · have hx1 : x₁ = v₁ := by
          rcases hz₁ with h0 | ⟨_, hy⟩ | ⟨_, hc, _⟩
          · exact Sum.inl.inj (Sum.inl.inj h0)
          · cases hy
          · cases hc
        subst hx1
        have h2 := hfrom2 c₂ hz₂
        rw [factorGraph_adj_inl_inr]
        dsimp only [map₂]
        rw [factorGraph_adj_inl_inr]
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨i, hι₂_inj ?_⟩
          have hspec := congrFun h2.choose_spec.2 i
          dsimp only [Function.comp_apply] at hspec
          rw [hspec, hi]
          simp [ι₂]
        · rintro ⟨i, hi⟩
          dsimp only at hi
          refine ⟨i, ?_⟩
          have hspec := congrFun h2.choose_spec.2 i
          dsimp only [Function.comp_apply] at hspec
          rw [← hspec, hi]
          simp [ι₂]
      · exact ⟨fun h ↦ (not_factorGraph_adj_inl_inl TG _ _ h).elim,
          fun h ↦ (not_factorGraph_adj_inl_inl T₂ _ _ h).elim⟩
      · exact ⟨fun h ↦ (not_factorGraph_adj_inl_inl TG _ _ h).elim,
          fun h ↦ (not_factorGraph_adj_inl_inl T₂ _ _ h).elim⟩
      · have h2 := hfrom2 c₂ hz₂
        rw [factorGraph_adj_inl_inr]
        dsimp only [map₂]
        rw [factorGraph_adj_inl_inr]
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨i, hι₂_inj ?_⟩
          have hspec := congrFun h2.choose_spec.2 i
          dsimp only [Function.comp_apply] at hspec
          rw [hspec, hi]
          simp [ι₂, y₁.2]
        · rintro ⟨i, hi⟩
          dsimp only at hi
          refine ⟨i, ?_⟩
          have hspec := congrFun h2.choose_spec.2 i
          dsimp only [Function.comp_apply] at hspec
          rw [← hspec, hi]
          simp [ι₂, y₁.2]
      · have hx2 : x₂ = v₁ := by
          rcases hz₂ with h0 | ⟨_, hy⟩ | ⟨_, hc, _⟩
          · exact Sum.inl.inj (Sum.inl.inj h0)
          · cases hy
          · cases hc
        subst hx2
        have h2 := hfrom2 c₁ hz₁
        rw [factorGraph_adj_inr_inl]
        dsimp only [map₂]
        rw [factorGraph_adj_inr_inl]
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨i, hι₂_inj ?_⟩
          have hspec := congrFun h2.choose_spec.2 i
          dsimp only [Function.comp_apply] at hspec
          rw [hspec, hi]
          simp [ι₂]
        · rintro ⟨i, hi⟩
          dsimp only at hi
          refine ⟨i, ?_⟩
          have hspec := congrFun h2.choose_spec.2 i
          dsimp only [Function.comp_apply] at hspec
          rw [← hspec, hi]
          simp [ι₂]
      · have h2 := hfrom2 c₁ hz₁
        rw [factorGraph_adj_inr_inl]
        dsimp only [map₂]
        rw [factorGraph_adj_inr_inl]
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨i, hι₂_inj ?_⟩
          have hspec := congrFun h2.choose_spec.2 i
          dsimp only [Function.comp_apply] at hspec
          rw [hspec, hi]
          simp [ι₂, y₂.2]
        · rintro ⟨i, hi⟩
          dsimp only at hi
          refine ⟨i, ?_⟩
          have hspec := congrFun h2.choose_spec.2 i
          dsimp only [Function.comp_apply] at hspec
          rw [← hspec, hi]
          simp [ι₂, y₂.2]
      · exact ⟨fun h ↦ (not_factorGraph_adj_inr_inr TG _ _ h).elim,
          fun h ↦ (not_factorGraph_adj_inr_inr T₂ _ _ h).elim⟩
    have hacyc₂ : ((factorGraph TG).induce S₂).IsAcyclic :=
      hT₂.isAcyclic.comap ⟨map₂, fun h ↦ (hmap₂_adj _ _).1 h⟩ hmap₂_inj
    -- Every `u : ↥S₂` reaches `⟨w₀, hw₂⟩` inside `S₂` via the path in `factorGraph T₂`.
    have hlift_path : ∀ (u : ↥S₂),
        ((factorGraph TG).induce S₂).Reachable u ⟨w₀, hw₂⟩ := by
      intro u
      obtain ⟨p⟩ := hT₂.connected (map₂ u) (.inl v₂)
      let q := p.toPath
      have hlift : ∀ {z y : γ₂ ⊕ Constraint T₂} (w : (factorGraph T₂).Walk z y),
          y = .inl v₂ → w.IsPath → ∀ (u' : ↥S₂), map₂ u' = z →
          ((factorGraph TG).induce S₂).Reachable u' ⟨w₀, hw₂⟩ := by
        intro z y w
        induction w with
        | nil =>
          intro hy _ u' hu'
          have hEq : u' = ⟨w₀, hw₂⟩ := hmap₂_inj (hu'.trans hy)
          rw [hEq]
        | @cons a b c hab w' ih =>
          intro hy hw u' hu'
          subst hy
          have hb_in : ∃ v' : ↥S₂, map₂ v' = b := by
            cases b with
            | inl y =>
              by_cases hyv : y = v₂
              · subst hyv; exact ⟨⟨w₀, hw₂⟩, rfl⟩
              · exact ⟨⟨.inl (.inr ⟨y, hyv⟩), .inr (.inl ⟨⟨y, hyv⟩, rfl⟩)⟩, rfl⟩
            | inr cB =>
              let cG : Constraint TG :=
                ⟨cB.rel, ι₂ ∘ cB.tuple,
                  (hmem_TG cB.rel (ι₂ ∘ cB.tuple)).2 (.inr ⟨cB.tuple, cB.mem, rfl⟩)⟩
              by_cases h1 : isFrom₁ cG
              · -- Then `cB.tuple` is constantly `v₂`, so its only neighbor in `T₂` is `inl v₂`.
                have hconst : ∀ i, cB.tuple i = v₂ := fun i ↦ by
                  rcases h1 with ⟨t₁, _, ht₁⟩
                  have hi := congrFun ht₁ i
                  dsimp only [Function.comp_apply, cG, ι₁, ι₂] at hi
                  split_ifs at hi with htv
                  exact htv
                cases a with
                | inr _ => exact (not_factorGraph_adj_inr_inr T₂ _ _ hab).elim
                | inl xA =>
                  rw [factorGraph_adj_inl_inr] at hab
                  obtain ⟨i, hi⟩ := hab
                  have hxA : xA = v₂ := hi.symm.trans (hconst i)
                  have hmem : Sum.inl xA ∈ w'.support := hxA.symm ▸ w'.end_mem_support
                  exact ((List.nodup_cons.1 hw.support_nodup).1 hmem).elim
              · refine ⟨⟨.inr cG, .inr (.inr ⟨cG, rfl, h1⟩)⟩, ?_⟩
                dsimp only [map₂]
                apply congrArg Sum.inr
                ext
                · rfl
                · refine heq_of_eq (funext fun i ↦ hι₂_inj ?_)
                  exact congrFun (hfrom2 cG (.inr (.inr ⟨cG, rfl, h1⟩))).choose_spec.2 i
          obtain ⟨v', hv'⟩ := hb_in
          have hadj' : ((factorGraph TG).induce S₂).Adj u' v' :=
            (hmap₂_adj u' v').2 (hu'.symm ▸ hv'.symm ▸ hab)
          exact hadj'.reachable.trans (ih rfl hw.of_cons v' hv')
      exact hlift q.1 rfl q.2 u rfl
    exact ⟨{ preconnected := fun u v ↦ (hlift_path u).trans (hlift_path v).symm
             nonempty := ⟨⟨w₀, hw₂⟩⟩ }, hacyc₂⟩
  exact isTree_of_cutVertex_union w₀ S₁ S₂ hcover hw₁ hw₂ hno_cross hT₁_ind hT₂_ind

/-- Homomorphism factorization for `glueAt`: rooted homomorphisms from `glueAt T₁ v₁ T₂ v₂`
count as the product of rooted homomorphisms from `T₁` and `T₂`. -/
theorem homAt_glueAt {σ : RelSignature.{u}} {γ₁ γ₂ α : Type*}
    (T₁ : RelStructure σ γ₁) (v₁ : γ₁) (T₂ : RelStructure σ γ₂) (v₂ : γ₂)
    (A : RelStructure σ α) (a : α) :
    homAt (glueAt T₁ v₁ T₂ v₂) (.inl v₁) A a = homAt T₁ v₁ A a * homAt T₂ v₂ A a := by
  classical
  let ι₁ : γ₁ → γ₁ ⊕ {y : γ₂ // y ≠ v₂} := Sum.inl
  let ι₂ : γ₂ → γ₁ ⊕ {y : γ₂ // y ≠ v₂} :=
    fun y ↦ @dite _ (y = v₂) (Classical.dec _) (fun _ ↦ Sum.inl v₁) (fun h ↦ Sum.inr ⟨y, h⟩)
  have hmem_TG : ∀ R t, t ∈ (glueAt T₁ v₁ T₂ v₂).rel R ↔
      (∃ t₁ ∈ T₁.rel R, ι₁ ∘ t₁ = t) ∨ (∃ t₂ ∈ T₂.rel R, ι₂ ∘ t₂ = t) :=
    fun R t ↦ mem_glueAt_rel_iff T₁ v₁ T₂ v₂ R t
  rw [homAt, homAt, homAt, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨h, hr⟩ ↦
        (⟨⟨h ∘ ι₁, fun {R t} ht ↦ h.map_rel ((hmem_TG R _).2 (.inl ⟨t, ht, rfl⟩))⟩, hr⟩,
         ⟨⟨h ∘ ι₂, fun {R t} ht ↦ h.map_rel ((hmem_TG R _).2 (.inr ⟨t, ht, rfl⟩))⟩,
          by change h (ι₂ v₂) = a; simp [ι₂, hr]⟩)
      invFun := fun (⟨h₁, hr₁⟩, ⟨h₂, hr₂⟩) ↦
        ⟨⟨Sum.elim h₁ (fun y ↦ h₂ y.1), fun {R t} ht ↦ by
          rcases (hmem_TG R t).1 ht with ⟨t₁, ht₁, rfl⟩ | ⟨t₂, ht₂, rfl⟩
          · exact h₁.map_rel ht₁
          · have hcomp : Sum.elim h₁ (fun y : {y : γ₂ // y ≠ v₂} ↦ h₂ y.1) ∘ (ι₂ ∘ t₂) =
                h₂ ∘ t₂ := funext fun i ↦ by
              dsimp only [Function.comp_apply, ι₂]
              split_ifs with hti
              · rw [Sum.elim_inl, hti, hr₁, hr₂]
              · rfl
            rw [hcomp]
            exact h₂.map_rel ht₂⟩, hr₁⟩
      left_inv := fun ⟨h, hr⟩ ↦ by
        apply Subtype.ext; ext z
        cases z with
        | inl x => rfl
        | inr y =>
          change h (ι₂ y.1) = h (.inr y)
          simp [ι₂, y.2]
      right_inv := fun (⟨h₁, hr₁⟩, ⟨h₂, hr₂⟩) ↦ by
        refine Prod.ext (Subtype.ext (by ext x; rfl)) (Subtype.ext (by
          ext y
          change Sum.elim h₁ (fun y : {y : γ₂ // y ≠ v₂} ↦ h₂ y.1) (ι₂ y) = h₂ y
          dsimp only [ι₂]
          split_ifs with hy
          · rw [Sum.elim_inl, hy, hr₁, hr₂]
          · rfl)) }

end Papers.lipics_mfcs_2021_27
