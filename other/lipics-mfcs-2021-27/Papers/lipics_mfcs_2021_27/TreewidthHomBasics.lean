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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# Acyclicity Factorization and Treewidth-to-Star-FTree Homomorphism Counts

Proves Appendix C of Butti and Dalmau (MFCS 2021):
- **Claim 12** (`claim_12`): for `k ≥ 1` and a signature `σ` of maximum arity at most `k`,
  equality of homomorphism counts from all finite `σ`-structures of treewidth `< k` into `A` and
  `B` is equivalent to equality of homomorphism counts from all finite `σ_k^*`-ftrees into `A_k^*`
  and `B_k^*`.
- **Lemma 3** (`lemma_3`): combining `theorem_2` and `claim_12`, `A ≡_k B` if and only if
  `homCount Q A = homCount Q B` for every finite `σ`-structure `Q` of treewidth `< k`.
-/

public section

open scoped BigOperators

namespace Papers.lipics_mfcs_2021_27

universe u v w

/-! ### 1. Acyclicity via Parent-Depth Orientation and Forest Factorization -/

/-- A simple graph admitting a parent orientation with strictly decreasing `ℕ`-depth is acyclic. -/
theorem isAcyclic_of_parent_depth {V : Type*} {G : SimpleGraph V}
    (p : V → Option V) (d : V → ℕ)
    (hadj : ∀ x y, G.Adj x y → p x = some y ∨ p y = some x)
    (hdec : ∀ x y, p x = some y → d y < d x) : G.IsAcyclic := by
  classical
  intro u w hw
  have hne : w.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.2 w.start_mem_support⟩
  obtain ⟨m, hm_mem, hm_max⟩ := w.support.toFinset.exists_max_image d hne
  have hm_supp : m ∈ w.support := List.mem_toFinset.1 hm_mem
  let w' := w.rotate m hm_supp
  have hw' : w'.IsCycle := hw.rotate hm_supp
  have hsupp_eq : ∀ x ∈ w'.support, d x ≤ d m := fun x hx ↦ by
    have hxw : x ∈ w.support := by
      cases hw's : w' with
      | nil =>
        rw [hw's, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ hm_supp
      | cons _ _ =>
        rw [hw's, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxt
        · exact hm_supp
        · have hxt' : x ∈ w'.support.tail := by rw [hw's, SimpleGraph.Walk.support_cons]; exact hxt
          exact List.mem_of_mem_tail ((w.support_rotate m hm_supp).perm.subset hxt')
    exact hm_max x (List.mem_toFinset.2 hxw)
  have hlen : 3 ≤ w'.length := hw'.three_le_length
  cases hw'def : w' with
  | nil => simp [hw'def] at hlen
  | cons hadj1 tail =>
    rename_i a
    have ha_supp : a ∈ w'.support := by
      rw [hw'def]; exact List.mem_cons_of_mem _ tail.start_mem_support
    have hda : d a ≤ d m := hsupp_eq a ha_supp
    have hpa : p m = some a := by
      rcases hadj m a hadj1 with h | h
      · exact h
      · exact (not_lt_of_ge hda (hdec a m h)).elim
    -- Find the penultimate vertex `b` of `w'`: the first step of `w'.reverse`.
    cases hrev : w'.reverse with
    | nil =>
      have : w'.reverse.length = w'.length := SimpleGraph.Walk.length_reverse w'
      rw [hrev] at this; simp at this; omega
    | cons hadj2 tail2 =>
      rename_i b
      have hb_supp : b ∈ w'.support := by
        have h1 : b ∈ w'.reverse.support := by
          rw [hrev]; exact List.mem_cons_of_mem _ tail2.start_mem_support
        rw [SimpleGraph.Walk.support_reverse] at h1
        exact List.mem_reverse.1 h1
      have hdb : d b ≤ d m := hsupp_eq b hb_supp
      have hpb : p m = some b := by
        rcases hadj m b hadj2 with h | h
        · exact h
        · exact (not_lt_of_ge hdb (hdec b m h)).elim
      have hab : a = b := Option.some.inj (hpa.symm.trans hpb)
      -- Extract penultimate vertex via `tail.reverse`
      have hlen_tail : 2 ≤ tail.length := by
        rw [hw'def] at hlen; simp at hlen; omega
      have hne_ab : a ≠ b := by
        intro heq
        subst heq
        -- Both the first edge of `w'` and the reversed last edge of `w'` are `s(m, a)`.
        have hedge_nd : w'.edges.Nodup := hw'.edges_nodup
        have hcons_edges : w'.edges = s(m, a) :: tail.edges := by rw [hw'def]; rfl
        have hrev_edges : w'.reverse.edges = s(m, a) :: tail2.edges := by rw [hrev]; rfl
        have hrev_eq : w'.reverse.edges = w'.edges.reverse := SimpleGraph.Walk.edges_reverse w'
        have hhead_cons : ∀ {l : List (Sym2 V)} (h : l ≠ []) (x : Sym2 V) (xs : List (Sym2 V)),
            l = x :: xs → l.head h = x := by
          rintro _ _ x xs rfl; rfl
        have hgetLast_cons : ∀ {l : List (Sym2 V)} (h : l ≠ []) (x : Sym2 V)
            (xs : List (Sym2 V)) (hxs : xs ≠ []),
            l = x :: xs → l.getLast h = xs.getLast hxs := by
          rintro _ _ x xs hxs rfl; exact List.getLast_cons hxs
        have hlast_eq : w'.edges.getLast (by rw [hcons_edges]; simp) = s(m, a) := by
          have h1 : w'.edges.reverse.head (by rw [← hrev_eq, hrev_edges]; simp) = s(m, a) :=
            hhead_cons _ _ _ (hrev_eq.symm.trans hrev_edges)
          rwa [List.head_reverse] at h1
        have htail_ne : tail.edges ≠ [] := by
          intro hempty
          have := SimpleGraph.Walk.length_edges tail
          rw [hempty] at this; simp at this; omega
        have hmem_tail : s(m, a) ∈ tail.edges := by
          have hgl : tail.edges.getLast htail_ne = s(m, a) :=
            (hgetLast_cons _ _ _ htail_ne hcons_edges).symm.trans hlast_eq
          rw [← hgl]
          exact List.getLast_mem htail_ne
        rw [hcons_edges, List.nodup_cons] at hedge_nd
        exact hedge_nd.1 hmem_tail
      exact hne_ab hab

/-- Connected component of a relational structure induced on the vertices belonging to a
connected component `C` of its factor graph. -/
private noncomputable def factorComponentStruct {σ : RelSignature.{u}} {α : Type v} [Fintype α]
    (T : RelStructure σ α) (C : (factorGraph T).ConnectedComponent) :
    RelStructure σ {a : α // (factorGraph T).connectedComponentMk (.inl a) = C} where
  rel R := by
    classical
    exact Finset.univ.filter fun t ↦ (fun i ↦ (t i).1) ∈ T.rel R

private theorem mem_factorComponentStruct {σ : RelSignature.{u}} {α : Type v}
    [Fintype α] (T : RelStructure σ α) (C : (factorGraph T).ConnectedComponent)
    (R : σ.Rel)
    (t : Fin (σ.arity R) → {a : α // (factorGraph T).connectedComponentMk (.inl a) = C}) :
    t ∈ (factorComponentStruct T C).rel R ↔ (fun i ↦ (t i).1) ∈ T.rel R := by
  classical
  simp [factorComponentStruct]

/-- Every connected component of a finite acyclic factor graph is an ftree. -/
private theorem isFTree_factorComponentStruct {σ : RelSignature.{u}} {α : Type v} [Fintype α]
    {T : RelStructure σ α} (hAcyc : (factorGraph T).IsAcyclic)
    (C : (factorGraph T).ConnectedComponent) :
    IsFTree (factorComponentStruct T C) := by
  rw [isFTree_iff]
  let TC := factorComponentStruct T C
  -- Embed `factorGraph TC` into `factorGraph T`
  let emb : {a : α // (factorGraph T).connectedComponentMk (.inl a) = C} ⊕ Constraint TC →
      α ⊕ Constraint T
    | .inl a => .inl a.1
    | .inr c => .inr ⟨c.rel, fun i ↦ (c.tuple i).1, (mem_factorComponentStruct T C _ _).1 c.mem⟩
  have hemb_inj : Function.Injective emb := by
    intro x y h
    cases x <;> cases y <;> dsimp only [emb] at h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · rename_i c₁ c₂
      have hc := Sum.inr.inj h
      cases c₁ with | mk R₁ t₁ m₁ =>
      cases c₂ with | mk R₂ t₂ m₂ =>
      have hrel : R₁ = R₂ := congrArg Constraint.rel hc
      subst hrel
      have htu : (fun i ↦ (t₁ i).1) = (fun i ↦ (t₂ i).1) := eq_of_heq (Constraint.mk.inj hc).2
      have ht : t₁ = t₂ := funext fun i ↦ Subtype.ext (congrFun htu i)
      subst ht; rfl
  have hemb_adj : ∀ x y, (factorGraph TC).Adj x y ↔ (factorGraph T).Adj (emb x) (emb y) := by
    intro x y
    cases x <;> cases y <;> dsimp only [emb]
    · simp only [not_factorGraph_adj_inl_inl]
    · rename_i a c
      simp only [factorGraph_adj_inl_inr]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
    · rename_i c a
      simp only [factorGraph_adj_inr_inl]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
    · simp only [not_factorGraph_adj_inr_inr]
  have hemb_comp : ∀ x, (factorGraph T).connectedComponentMk (emb x) = C := by
    rintro (⟨a, ha⟩ | c)
    · exact ha
    · have h0 := (c.tuple ⟨0, σ.arity_pos c.rel⟩).2
      have hadj : (factorGraph T).Adj (.inl (c.tuple ⟨0, σ.arity_pos c.rel⟩).1) (emb (.inr c)) :=
        (factorGraph_adj_inl_inr T _ _).2 ⟨⟨0, σ.arity_pos c.rel⟩, rfl⟩
      exact (SimpleGraph.ConnectedComponent.eq.2 hadj.reachable).symm.trans h0
  have hemb_surj : ∀ z : α ⊕ Constraint T, (factorGraph T).connectedComponentMk z = C →
      ∃ x, emb x = z := by
    rintro (a | c) hC
    · exact ⟨.inl ⟨a, hC⟩, rfl⟩
    · have hmem : ∀ i : Fin (σ.arity c.rel),
          (factorGraph T).connectedComponentMk (.inl (c.tuple i)) = C := fun i ↦ by
        have hadj : (factorGraph T).Adj (.inl (c.tuple i)) (.inr c) :=
          (factorGraph_adj_inl_inr T _ _).2 ⟨i, rfl⟩
        exact (SimpleGraph.ConnectedComponent.eq.2 hadj.reachable).trans hC
      refine ⟨.inr ⟨c.rel, fun i ↦ ⟨c.tuple i, hmem i⟩,
        (mem_factorComponentStruct T C c.rel _).2 c.mem⟩, ?_⟩
      rfl
  let hom : factorGraph TC →g factorGraph T := ⟨emb, fun h ↦ (hemb_adj _ _).1 h⟩
  constructor
  · -- Connected
    have hne : Nonempty ({a : α // (factorGraph T).connectedComponentMk (.inl a) = C} ⊕
        Constraint TC) := by
      obtain ⟨z, hz⟩ := C.exists_rep
      obtain ⟨x, _⟩ := hemb_surj z hz
      exact ⟨x⟩
    refine ⟨fun x y ↦ ?_⟩
    have hreach : (factorGraph T).Reachable (emb x) (emb y) :=
      SimpleGraph.ConnectedComponent.eq.1 ((hemb_comp x).trans (hemb_comp y).symm)
    obtain ⟨w⟩ := hreach
    have liftWalk : ∀ {u v : α ⊕ Constraint T} (p : (factorGraph T).Walk u v)
        (x₀ y₀), emb x₀ = u → emb y₀ = v → (factorGraph TC).Reachable x₀ y₀ := by
      intro u v p
      induction p with
      | nil =>
        intro x₀ y₀ hx hy
        have : x₀ = y₀ := hemb_inj (hx.trans hy.symm)
        subst this; exact SimpleGraph.Reachable.refl _
      | cons hadj tail ih =>
        rename_i u₁ u₂ u₃
        intro x₀ y₀ hx hy
        have hu₂C : (factorGraph T).connectedComponentMk u₂ = C := by
          have := SimpleGraph.ConnectedComponent.eq.2 hadj.reachable
          rw [← this, ← hx]; exact hemb_comp x₀
        obtain ⟨x₁, hx₁⟩ := hemb_surj u₂ hu₂C
        have hadj' : (factorGraph TC).Adj x₀ x₁ := (hemb_adj x₀ x₁).2 (by rw [hx, hx₁]; exact hadj)
        exact hadj'.reachable.trans (ih x₁ y₀ hx₁ hy)
    exact liftWalk w x y rfl rfl
  · -- Acyclic
    intro u w hw
    have hw_map : (w.map hom).IsCycle := by
      refine hw.map (f := hom) hemb_inj
    exact hAcyc (w.map hom) hw_map

private theorem homCount_eq_prod_components {σ : RelSignature.{u}}
    {γ : Type*} {δ : Type*} [Fintype γ] (T : RelStructure σ γ)
    [Fintype (factorGraph T).ConnectedComponent] (X : RelStructure σ δ) :
    homCount T X = ∏ C : (factorGraph T).ConnectedComponent,
      homCount (factorComponentStruct T C) X := by
  classical
  have heq : RelHom T X ≃
      ∀ C : (factorGraph T).ConnectedComponent, RelHom (factorComponentStruct T C) X :=
    { toFun := fun f C ↦
        { toFun := fun a ↦ f a.1
          map_rel := fun {R} {t} ht ↦
            f.map_rel ((mem_factorComponentStruct T C R t).1 ht) }
      invFun := fun g ↦
        { toFun := fun a ↦ g ((factorGraph T).connectedComponentMk (.inl a)) ⟨a, rfl⟩
          map_rel := fun {R} {t} ht ↦ by
            let C := (factorGraph T).connectedComponentMk (.inl (t ⟨0, σ.arity_pos R⟩))
            have hC : ∀ i : Fin (σ.arity R),
                (factorGraph T).connectedComponentMk (.inl (t i)) = C := fun i ↦ by
              have h1 : (factorGraph T).Adj (.inl (t i)) (.inr ⟨R, t, ht⟩) :=
                (factorGraph_adj_inl_inr T _ _).2 ⟨i, rfl⟩
              have h2 : (factorGraph T).Adj (.inl (t ⟨0, σ.arity_pos R⟩)) (.inr ⟨R, t, ht⟩) :=
                (factorGraph_adj_inl_inr T _ _).2 ⟨⟨0, σ.arity_pos R⟩, rfl⟩
              exact SimpleGraph.ConnectedComponent.eq.2 (h1.reachable.trans h2.reachable.symm)
            have htC : (fun i ↦ (⟨t i, hC i⟩ :
                {a : γ // (factorGraph T).connectedComponentMk (.inl a) = C})) ∈
                (factorComponentStruct T C).rel R :=
              (mem_factorComponentStruct T C R _).2 ht
            have hmap := (g C).map_rel htC
            have hfun : (fun i ↦ g ((factorGraph T).connectedComponentMk (.inl (t i)))
                ⟨t i, rfl⟩) = fun i ↦ (g C) ⟨t i, hC i⟩ := by
              funext i
              have haux : ∀ (C' : (factorGraph T).ConnectedComponent)
                  (hc : (factorGraph T).connectedComponentMk (.inl (t i)) = C')
                  (h' : C' = C), (g C') ⟨t i, hc⟩ = (g C) ⟨t i, hc.trans h'⟩ := by
                rintro _ _ rfl; rfl
              exact haux _ rfl (hC i)
            change (fun i ↦ g ((factorGraph T).connectedComponentMk (.inl (t i))) ⟨t i, rfl⟩) ∈
              X.rel R
            rw [hfun]; exact hmap }
      left_inv := fun f ↦ by ext a; rfl
      right_inv := fun g ↦ by
        funext C; ext ⟨a, ha⟩
        dsimp only
        have haux : ∀ (C' : (factorGraph T).ConnectedComponent)
            (hc : (factorGraph T).connectedComponentMk (.inl a) = C')
            (h' : C' = C), (g C') ⟨a, hc⟩ = (g C) ⟨a, hc.trans h'⟩ := by
          rintro _ _ rfl; rfl
        exact haux _ rfl ha }
  rw [homCount_eq_card, Nat.card_congr heq, Nat.card_pi]
  simp only [homCount_eq_card]

/-- If two structures `A, B` agree on homomorphism counts from every finite ftree, then they also
agree on homomorphism counts from every finite structure with an acyclic factor graph. -/
theorem homCount_eq_of_isAcyclic {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} {γ : Type*} [Finite γ]
    {A : RelStructure σ α} {B : RelStructure σ β}
    (hFT : ∀ (M : ℕ) (T : RelStructure σ (Fin M)), IsFTree T → homCount T A = homCount T B)
    (T : RelStructure σ γ) (hAcyc : (factorGraph T).IsAcyclic) :
    homCount T A = homCount T B := by
  classical
  have : Fintype γ := Fintype.ofFinite γ
  have : Fintype (factorGraph T).ConnectedComponent := Fintype.ofFinite _
  rw [homCount_eq_prod_components T A, homCount_eq_prod_components T B]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  let TC := factorComponentStruct T C
  have hTC : IsFTree TC := isFTree_factorComponentStruct hAcyc C
  let e := Fintype.equivFin {a : γ // (factorGraph T).connectedComponentMk (.inl a) = C}
  let TC' := TC.reindex e
  have hiso : RelIso TC TC' := TC.reindexIso e
  have hTC' : IsFTree TC' := by
    rw [isFTree_iff] at hTC ⊢
    -- Factor graph isomorphism from `hiso`
    let fgEquiv : ({a : γ // (factorGraph T).connectedComponentMk (.inl a) = C} ⊕ Constraint TC) ≃
        (Fin (Fintype.card {a : γ // (factorGraph T).connectedComponentMk (.inl a) = C}) ⊕
          Constraint TC') :=
      Equiv.sumCongr hiso.toEquiv
        { toFun := fun c ↦ ⟨c.rel, hiso.toEquiv ∘ c.tuple, hiso.map_rel_iff.2 c.mem⟩
          invFun := fun c ↦ ⟨c.rel, hiso.toEquiv.symm ∘ c.tuple,
            hiso.map_rel_iff.1 (by
              have heq : (hiso.toEquiv ∘ (hiso.toEquiv.symm ∘ c.tuple)) = c.tuple :=
                funext fun i ↦ hiso.toEquiv.apply_symm_apply (c.tuple i)
              rw [heq]; exact c.mem)⟩
          left_inv := fun c ↦ by
            cases c with | mk R t m =>
            refine Constraint.ext rfl
              (heq_of_eq (funext fun i ↦ hiso.toEquiv.symm_apply_apply (t i)))
          right_inv := fun c ↦ by
            cases c with | mk R t m =>
            refine Constraint.ext rfl
              (heq_of_eq (funext fun i ↦ hiso.toEquiv.apply_symm_apply (t i))) }
    let fgIso : factorGraph TC ≃g factorGraph TC' :=
      { toEquiv := fgEquiv
        map_rel_iff' := by
          rintro (a | c) (a' | c')
          · simp [fgEquiv, not_factorGraph_adj_inl_inl]
          · simp only [fgEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
              factorGraph_adj_inl_inr]
            constructor
            · rintro ⟨i, hi⟩; exact ⟨i, hiso.toEquiv.injective hi⟩
            · rintro ⟨i, hi⟩; exact ⟨i, congrArg hiso.toEquiv hi⟩
          · simp only [fgEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
              factorGraph_adj_inr_inl]
            constructor
            · rintro ⟨i, hi⟩; exact ⟨i, hiso.toEquiv.injective hi⟩
            · rintro ⟨i, hi⟩; exact ⟨i, congrArg hiso.toEquiv hi⟩
          · simp [fgEquiv, not_factorGraph_adj_inr_inr] }
    exact ⟨fgIso.connected_iff.1 hTC.1, fun u w hw ↦
      hTC.2 (w.map fgIso.symm.toHom) (hw.map fgIso.symm.injective)⟩
  rw [homCount_congr_left hiso A, homCount_congr_left hiso B]
  exact hFT _ TC' hTC'

/-! ### 2. Claim 12 Forward Direction: Treewidth `< k` Implies `σ_k^*`-FTrees -/

/-- The forced carrier tag (`Fin k` for a tuple of length `j + 1`, or `σ.Rel` for an `R`-constraint)
of a vertex appearing at position `i` of a constraint of relation `R* : StarRel σ k`. -/
private def starForcedTag {σ : RelSignature.{u}} {k : ℕ} :
    (R : StarRel σ k) → Fin ((starSignature σ k).arity R) → Fin k ⊕ σ.Rel
  | .tupleEq j _, _ => .inl j
  | .tupleProj j j' _, i => if i = 0 then .inl j else .inl j'
  | .conEq R _, _ => .inr R
  | .conProj R j _, i => if i = 0 then .inr R else .inl j

/-- The tag of an element of `StarCarrier X k`. -/
private def starCarrierTag {σ : RelSignature.{u}} {α : Type v} {k : ℕ} {X : RelStructure σ α} :
    StarCarrier X k → Fin k ⊕ σ.Rel
  | .tuple j _ => .inl j
  | .constraint c => .inr c.rel

private def starTagArity {σ : RelSignature.{u}} {k : ℕ} : Fin k ⊕ σ.Rel → ℕ
  | .inl j => j.1 + 1
  | .inr R => σ.arity R

private theorem starTagArity_le {σ : RelSignature.{u}} {k : ℕ}
    (har : ∀ R : σ.Rel, σ.arity R ≤ k) (tag : Fin k ⊕ σ.Rel) :
    starTagArity tag ≤ k := by
  cases tag with
  | inl j => exact j.2
  | inr R => exact har R

private theorem starCarrierTag_eq_forced {σ : RelSignature.{u}}
    {α : Type v} [Fintype α] {k : ℕ} {X : RelStructure σ α}
    {R : StarRel σ k} {u : Fin ((starSignature σ k).arity R) → StarCarrier X k}
    (hu : u ∈ (starStructure X k).rel R) (i : Fin ((starSignature σ k).arity R)) :
    starCarrierTag (u i) = starForcedTag R i := by
  cases R with
  | tupleEq j S =>
    rcases (mem_starStructure_tupleEq X k j S u).1 hu with ⟨t, h0, _⟩
    rw [Fin.eq_zero i, h0]; rfl
  | tupleProj j j' idx =>
    rcases (mem_starStructure_tupleProj X k j j' idx u).1 hu with ⟨t, h0, h1⟩
    fin_cases i
    · simp [h0, starCarrierTag, starForcedTag]
    · simp [h1, starCarrierTag, starForcedTag]
  | conEq R S =>
    rcases (mem_starStructure_conEq X k R S u).1 hu with ⟨t, ht, h0, _⟩
    rw [Fin.eq_zero i, h0]; rfl
  | conProj R j idx =>
    rcases (mem_starStructure_conProj X k R j idx u).1 hu with ⟨t, ht, h0, h1⟩
    fin_cases i
    · simp [h0, starCarrierTag, starForcedTag]
    · simp [h1, starCarrierTag, starForcedTag]

/-- Extract the underlying coordinate tuple of `x : StarCarrier X k` given its tag. -/
private def starCarrierCoord {σ : RelSignature.{u}} {α : Type v} {k : ℕ} {X : RelStructure σ α}
    (x : StarCarrier X k) : Fin (starTagArity (starCarrierTag x)) → α :=
  match x with
  | .tuple _ t => t
  | .constraint c => c.tuple

/-- A relational isomorphism `X ≃ Y` induces a relational isomorphism `X_k^* ≃ Y_k^*`. -/
def starStructureIso {σ : RelSignature.{u}}
    {α : Type v} {β : Type w} [Fintype α] [Fintype β]
    {X : RelStructure σ α} {Y : RelStructure σ β}
    (e : RelIso X Y) (k : ℕ) :
    RelIso (starStructure X k) (starStructure Y k) where
  toEquiv :=
    { toFun := fun
        | .tuple j t => .tuple j (e.toEquiv ∘ t)
        | .constraint c => .constraint ⟨c.rel, e.toEquiv ∘ c.tuple, e.map_rel_iff.2 c.mem⟩
      invFun := fun
        | .tuple j t => .tuple j (e.toEquiv.symm ∘ t)
        | .constraint c => .constraint ⟨c.rel, e.toEquiv.symm ∘ c.tuple,
            e.map_rel_iff.1 (by
              have heq : (e.toEquiv ∘ (e.toEquiv.symm ∘ c.tuple)) = c.tuple :=
                funext fun i ↦ e.toEquiv.apply_symm_apply (c.tuple i)
              rw [heq]; exact c.mem)⟩
      left_inv := fun
        | .tuple j t => by
            dsimp only; congr 1; funext i; exact e.toEquiv.symm_apply_apply (t i)
        | .constraint c => by
            cases c with | mk R t m =>
            dsimp only; congr 1
            exact Constraint.ext rfl (heq_of_eq (funext fun i ↦ e.toEquiv.symm_apply_apply (t i)))
      right_inv := fun
        | .tuple j t => by
            dsimp only; congr 1; funext i; exact e.toEquiv.apply_symm_apply (t i)
        | .constraint c => by
            cases c with | mk R t m =>
            dsimp only; congr 1
            exact Constraint.ext rfl (heq_of_eq (funext fun i ↦ e.toEquiv.apply_symm_apply (t i))) }
  map_rel_iff := by
    intro Rs u
    have hinv_mem : ∀ {R : σ.Rel} {t : Fin (σ.arity R) → β},
        t ∈ Y.rel R → (e.toEquiv.symm ∘ t) ∈ X.rel R := fun {R} {t} ht ↦
      e.map_rel_iff.1 (by
        have heq : (e.toEquiv ∘ (e.toEquiv.symm ∘ t)) = t :=
          funext fun i ↦ e.toEquiv.apply_symm_apply (t i)
        rw [heq]; exact ht)
    cases Rs with
    | tupleEq j S =>
      rw [mem_starStructure_tupleEq, mem_starStructure_tupleEq]
      constructor
      · rintro ⟨t, h0, heqS⟩
        dsimp only [Function.comp_apply] at h0
        refine ⟨e.toEquiv.symm ∘ t, ?_,
          fun i hi i' hi' ↦ congrArg e.toEquiv.symm (heqS i hi i' hi')⟩
        cases hu0 : u 0 with
        | tuple j' t' =>
          rw [hu0] at h0
          rcases StarCarrier.tuple.inj h0 with ⟨rfl, ht'⟩
          congr 1; funext i; exact (e.toEquiv.symm_apply_apply (t' i)).symm.trans
            (congrArg e.toEquiv.symm (congrFun (eq_of_heq ht') i))
        | constraint _ => rw [hu0] at h0; cases h0
      · rintro ⟨t, h0, heqS⟩
        refine ⟨e.toEquiv ∘ t, ?_, fun i hi i' hi' ↦ congrArg e.toEquiv (heqS i hi i' hi')⟩
        dsimp only [Function.comp_apply]; rw [h0]; rfl
    | tupleProj j j' idx =>
      rw [mem_starStructure_tupleProj, mem_starStructure_tupleProj]
      constructor
      · rintro ⟨t, h0, h1⟩
        dsimp only [Function.comp_apply] at h0 h1
        refine ⟨e.toEquiv.symm ∘ t, ?_, ?_⟩
        · cases hu0 : u 0 with
          | tuple j1 t1 =>
            rw [hu0] at h0
            rcases StarCarrier.tuple.inj h0 with ⟨rfl, ht1⟩
            congr 1; funext i; exact (e.toEquiv.symm_apply_apply (t1 i)).symm.trans
              (congrArg e.toEquiv.symm (congrFun (eq_of_heq ht1) i))
          | constraint _ => rw [hu0] at h0; cases h0
        · cases hu1 : u 1 with
          | tuple j1 t1 =>
            rw [hu1] at h1
            rcases StarCarrier.tuple.inj h1 with ⟨rfl, ht1⟩
            congr 1; funext i; exact (e.toEquiv.symm_apply_apply (t1 i)).symm.trans
              (congrArg e.toEquiv.symm (congrFun (eq_of_heq ht1) i))
          | constraint _ => rw [hu1] at h1; cases h1
      · rintro ⟨t, h0, h1⟩
        refine ⟨e.toEquiv ∘ t, ?_, ?_⟩
        · dsimp only [Function.comp_apply]; rw [h0]; rfl
        · dsimp only [Function.comp_apply]; rw [h1]; rfl
    | conEq R S =>
      rw [mem_starStructure_conEq, mem_starStructure_conEq]
      constructor
      · rintro ⟨t, hmem, h0, heqS⟩
        dsimp only [Function.comp_apply] at h0
        refine ⟨e.toEquiv.symm ∘ t, hinv_mem hmem, ?_,
          fun i hi i' hi' ↦ congrArg e.toEquiv.symm (heqS i hi i' hi')⟩
        cases hu0 : u 0 with
        | tuple _ _ => rw [hu0] at h0; cases h0
        | constraint c =>
          rw [hu0] at h0
          have hc := StarCarrier.constraint.inj h0
          cases c with | mk R' t' m' =>
          have hR : R' = R := congrArg Constraint.rel hc
          subst hR
          have ht' : e.toEquiv ∘ t' = t := eq_of_heq (Constraint.mk.inj hc).2
          congr 1; exact Constraint.ext rfl (heq_of_eq (funext fun i ↦
            (e.toEquiv.symm_apply_apply (t' i)).symm.trans
              (congrArg e.toEquiv.symm (congrFun ht' i))))
      · rintro ⟨t, hmem, h0, heqS⟩
        refine ⟨e.toEquiv ∘ t, e.map_rel_iff.2 hmem, ?_,
          fun i hi i' hi' ↦ congrArg e.toEquiv (heqS i hi i' hi')⟩
        dsimp only [Function.comp_apply]; rw [h0]; rfl
    | conProj R j idx =>
      rw [mem_starStructure_conProj, mem_starStructure_conProj]
      constructor
      · rintro ⟨t, hmem, h0, h1⟩
        dsimp only [Function.comp_apply] at h0 h1
        refine ⟨e.toEquiv.symm ∘ t, hinv_mem hmem, ?_, ?_⟩
        · cases hu0 : u 0 with
          | tuple _ _ => rw [hu0] at h0; cases h0
          | constraint c =>
            rw [hu0] at h0
            have hc := StarCarrier.constraint.inj h0
            cases c with | mk R' t' m' =>
            have hR : R' = R := congrArg Constraint.rel hc
            subst hR
            have ht' : e.toEquiv ∘ t' = t := eq_of_heq (Constraint.mk.inj hc).2
            congr 1; exact Constraint.ext rfl (heq_of_eq (funext fun i ↦
              (e.toEquiv.symm_apply_apply (t' i)).symm.trans
                (congrArg e.toEquiv.symm (congrFun ht' i))))
        · cases hu1 : u 1 with
          | tuple j1 t1 =>
            rw [hu1] at h1
            rcases StarCarrier.tuple.inj h1 with ⟨rfl, ht1⟩
            congr 1; funext i; exact (e.toEquiv.symm_apply_apply (t1 i)).symm.trans
              (congrArg e.toEquiv.symm (congrFun (eq_of_heq ht1) i))
          | constraint _ => rw [hu1] at h1; cases h1
      · rintro ⟨t, hmem, h0, h1⟩
        refine ⟨e.toEquiv ∘ t, e.map_rel_iff.2 hmem, ?_, ?_⟩
        · dsimp only [Function.comp_apply]; rw [h0]; rfl
        · dsimp only [Function.comp_apply]; rw [h1]; rfl

/-- Claim 12 `(1) → (2)`: if `A` and `B` (on `Type 0` carriers) have the same homomorphism counts
from all finite `σ`-structures of treewidth `< k` (where `∀ R, σ.arity R ≤ k` and `1 ≤ k`), then
`A_k^*` and `B_k^*` have the same homomorphism counts from all finite `σ_k^*`-ftrees. -/
theorem homCount_starFTree_of_treewidth {σ : RelSignature.{u}}
    {α β : Type} [Fintype α] [Fintype β]
    {k : ℕ} (hk : 1 ≤ k) (har : ∀ R : σ.Rel, σ.arity R ≤ k)
    {A : RelStructure σ α} {B : RelStructure σ β}
    (hTW : ∀ (N : ℕ) (Q : RelStructure σ (Fin N)),
      HasTreewidthLt Q k → homCount Q A = homCount Q B) :
    ∀ (M : ℕ) (T : RelStructure (starSignature σ k) (Fin M)),
      IsFTree T → homCount T (starStructure A k) = homCount T (starStructure B k) := by
  classical
  intro M T hT
  have hT_tree : (factorGraph T).IsTree := isFTree_iff.1 hT
  by_cases hCempty : IsEmpty (Constraint T)
  · -- Case A: T has no constraints; since factorGraph T is connected, M = 1!
    have hM1 : M = 1 := by
      have hconn := hT_tree.1
      have hne : Nonempty (Fin M) := by
        obtain ⟨z⟩ := hconn.nonempty
        rcases z with a | c
        · exact ⟨a⟩
        · exact (hCempty.false c).elim
      have hsub : Subsingleton (Fin M) := ⟨fun a₁ a₂ ↦ by
        obtain ⟨w⟩ := hconn.preconnected (.inl a₁) (.inl a₂)
        cases w with
        | nil => rfl
        | cons hadj _ =>
          rename_i z _
          rcases z with a' | c
          · exact (not_factorGraph_adj_inl_inl T a₁ a' hadj).elim
          · exact (hCempty.false c).elim⟩
      have hcard := Fintype.card_eq_one_iff.2 ⟨hne.some, fun y ↦ hsub.elim y hne.some⟩
      simpa using hcard
    subst hM1
    have hcount_single : ∀ {γ : Type} [Fintype γ] (X : RelStructure σ γ),
        homCount T (starStructure X k) =
          (∑ j : Fin k, Fintype.card γ ^ (j.1 + 1)) + ∑ R : σ.Rel, (X.rel R).card := by
      intro γ _ X
      have heq : RelHom T (starStructure X k) ≃ StarCarrier X k :=
        { toFun := fun f ↦ f 0
          invFun := fun x ↦ ⟨fun _ ↦ x, fun {R} {t} ht ↦ (hCempty.false ⟨R, t, ht⟩).elim⟩
          left_inv := fun f ↦ by ext i; rw [Fin.eq_zero i]; rfl
          right_inv := fun _ ↦ rfl }
      rw [homCount_eq_card, Nat.card_congr heq, Nat.card_eq_fintype_card,
        Fintype.card_congr (starCarrierEquiv X k), Fintype.card_sum, Fintype.card_sigma]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by simp
      · have hcon : Constraint X ≃ Σ R : σ.Rel, {t : Fin (σ.arity R) → γ // t ∈ X.rel R} :=
          { toFun := fun c ↦ ⟨c.rel, ⟨c.tuple, c.mem⟩⟩
            invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
            left_inv := fun c ↦ by cases c; rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.card_congr hcon, Fintype.card_sigma]
        refine Finset.sum_congr rfl fun R _ ↦ Fintype.card_coe (X.rel R)
    rw [hcount_single A, hcount_single B]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      -- Edgeless structure on Fin (j.1 + 1) has treewidth < k
      let E : RelStructure σ (Fin (j.1 + 1)) := ⟨fun _ ↦ ∅⟩
      have hE_tw : HasTreewidthLt E k := by
        refine hasTreewidthLt_iff.2 ⟨1,
          { tree := ⊥
            isTree := ⟨⟨fun u v ↦ by rw [Fin.eq_zero u, Fin.eq_zero v]⟩,
              fun _ w hw ↦ by
                have hlen := hw.three_le_length
                cases w with
                | nil => simp at hlen
                | cons hadj _ => exact False.elim hadj⟩
            bag := fun _ ↦ Finset.univ
            exists_mem_bag := fun a ↦ ⟨0, Finset.mem_univ a⟩
            exists_constraint_mem_bag := fun c ↦ (Finset.notMem_empty _ c.mem).elim
            preconnected_bag := fun _ u v ↦ by
              have : u = v := Subtype.ext (by rw [Fin.eq_zero u.1, Fin.eq_zero v.1])
              rw [this] }, ?_⟩
        rw [TreeDecomposition.width_lt_iff _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)]
        intro _; simp
      have hE_cnt : ∀ {γ : Type} [Fintype γ] (X : RelStructure σ γ),
          homCount E X = Fintype.card γ ^ (j.1 + 1) := fun X ↦ by
        have e : RelHom E X ≃ (Fin (j.1 + 1) → _) :=
          { toFun := fun f ↦ f.toFun
            invFun := fun f ↦ ⟨f, fun ht ↦ (Finset.notMem_empty _ ht).elim⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [homCount_eq_card, Nat.card_congr e, Nat.card_eq_fintype_card]; simp
      rw [← hE_cnt A, ← hE_cnt B]
      exact hTW (j.1 + 1) E hE_tw
    · refine Finset.sum_congr rfl fun R _ ↦ ?_
      -- Single-constraint structure on Fin (σ.arity R) has treewidth < k
      let S : RelStructure σ (Fin (σ.arity R)) :=
        ⟨fun R' ↦ if h : R' = R then {fun i ↦ h ▸ i} else ∅⟩
      have hS_tw : HasTreewidthLt S k := by
        refine hasTreewidthLt_iff.2 ⟨1,
          { tree := ⊥
            isTree := ⟨⟨fun u v ↦ by rw [Fin.eq_zero u, Fin.eq_zero v]⟩,
              fun _ w hw ↦ by
                have hlen := hw.three_le_length
                cases w with
                | nil => simp at hlen
                | cons hadj _ => exact False.elim hadj⟩
            bag := fun _ ↦ Finset.univ
            exists_mem_bag := fun a ↦ ⟨0, Finset.mem_univ a⟩
            exists_constraint_mem_bag := fun _ ↦ ⟨0, fun _ ↦ Finset.mem_univ _⟩
            preconnected_bag := fun _ u v ↦ by
              have : u = v := Subtype.ext (by rw [Fin.eq_zero u.1, Fin.eq_zero v.1])
              rw [this] }, ?_⟩
        rw [TreeDecomposition.width_lt_iff _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)]
        intro _; simpa using har R
      have hS_cnt : ∀ {γ : Type} [Fintype γ] (X : RelStructure σ γ),
          homCount S X = (X.rel R).card := fun X ↦ by
        have e : RelHom S X ≃ {t : Fin (σ.arity R) → _ // t ∈ X.rel R} :=
          { toFun := fun f ↦ ⟨f.toFun, f.map_rel (by simp [S])⟩
            invFun := fun t ↦ ⟨t.1, fun {R'} {u} hu ↦ by
              dsimp only [S] at hu
              by_cases hR : R' = R
              · subst hR
                simp only [dite_true, Finset.mem_singleton] at hu
                subst hu; exact t.2
              · simp [hR] at hu⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [homCount_eq_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [← hS_cnt A, ← hS_cnt B]
      exact hTW (σ.arity R) S hS_tw
  · -- Case B: Constraint T is nonempty!
    have hCne : Nonempty (Constraint T) := not_isEmpty_iff.1 hCempty
    -- Every vertex of T is incident to at least one constraint.
    have hinc : ∀ v : Fin M, ∃ (c : Constraint T) (i : Fin ((starSignature σ k).arity c.rel)),
        c.tuple i = v := by
      intro v
      obtain ⟨c₀⟩ := hCne
      obtain ⟨w⟩ := hT_tree.1.preconnected (.inl v) (.inr c₀)
      cases w with
      | cons hadj _ =>
        rename_i z _
        rcases z with v' | c
        · exact (not_factorGraph_adj_inl_inl T v v' hadj).elim
        · rcases (factorGraph_adj_inl_inr T v c).1 hadj with ⟨i, hi⟩
          exact ⟨c, i, hi⟩
    -- Check whether all constraints agree on forced tags at every vertex.
    by_cases hcompat : ∀ (c₁ c₂ : Constraint T)
        (i₁ : Fin ((starSignature σ k).arity c₁.rel))
        (i₂ : Fin ((starSignature σ k).arity c₂.rel)),
        c₁.tuple i₁ = c₂.tuple i₂ → starForcedTag c₁.rel i₁ = starForcedTag c₂.rel i₂
    · -- Compatible tags: assign each vertex its unique forced tag.
      let ty : Fin M → Fin k ⊕ σ.Rel := fun v ↦
        starForcedTag (hinc v).choose.rel (hinc v).choose_spec.choose
      have hty : ∀ (c : Constraint T) (i : Fin ((starSignature σ k).arity c.rel)),
          ty (c.tuple i) = starForcedTag c.rel i := fun c i ↦
        hcompat (hinc (c.tuple i)).choose c
          (hinc (c.tuple i)).choose_spec.choose i
          (hinc (c.tuple i)).choose_spec.choose_spec
      -- Pre-universe P = Σ v : Fin M, Fin (starTagArity (ty v))
      let P := Σ v : Fin M, Fin (starTagArity (ty v))
      -- Helper to cast indices when tag matches
      have hty0_tEq : ∀ (c : Constraint T) (j : Fin k) (S : Finset (Fin (j.1 + 1)))
          (hR : c.rel = .tupleEq j S),
          starTagArity (ty (c.tuple (hR ▸ (0 : Fin 1)))) = j.1 + 1 := by
        intro c j S hR
        cases c with | mk R' t' m' => dsimp only at hR; subst hR; rw [hty ⟨_, t', m'⟩]; rfl
      have hty0_tProj : ∀ (c : Constraint T) (j j' : Fin k)
          (idx : Fin (j'.1 + 1) → Fin (j.1 + 1)) (hR : c.rel = .tupleProj j j' idx),
          starTagArity (ty (c.tuple (hR ▸ (0 : Fin 2)))) = j.1 + 1 := by
        intro c j j' idx hR
        cases c with | mk R' t' m' => dsimp only at hR; subst hR; rw [hty ⟨_, t', m'⟩]; rfl
      have hty1_tProj : ∀ (c : Constraint T) (j j' : Fin k)
          (idx : Fin (j'.1 + 1) → Fin (j.1 + 1)) (hR : c.rel = .tupleProj j j' idx),
          starTagArity (ty (c.tuple (hR ▸ (1 : Fin 2)))) = j'.1 + 1 := by
        intro c j j' idx hR
        cases c with | mk R' t' m' => dsimp only at hR; subst hR; rw [hty ⟨_, t', m'⟩]; rfl
      have hty0_cEq : ∀ (c : Constraint T) (R : σ.Rel) (S : Finset (Fin (σ.arity R)))
          (hR : c.rel = .conEq R S),
          starTagArity (ty (c.tuple (hR ▸ (0 : Fin 1)))) = σ.arity R := by
        intro c R S hR
        cases c with | mk R' t' m' => dsimp only at hR; subst hR; rw [hty ⟨_, t', m'⟩]; rfl
      have hty0_cProj : ∀ (c : Constraint T) (R : σ.Rel) (j : Fin k)
          (idx : Fin (j.1 + 1) → Fin (σ.arity R)) (hR : c.rel = .conProj R j idx),
          starTagArity (ty (c.tuple (hR ▸ (0 : Fin 2)))) = σ.arity R := by
        intro c R j idx hR
        cases c with | mk R' t' m' => dsimp only at hR; subst hR; rw [hty ⟨_, t', m'⟩]; rfl
      have hty1_cProj : ∀ (c : Constraint T) (R : σ.Rel) (j : Fin k)
          (idx : Fin (j.1 + 1) → Fin (σ.arity R)) (hR : c.rel = .conProj R j idx),
          starTagArity (ty (c.tuple (hR ▸ (1 : Fin 2)))) = j.1 + 1 := by
        intro c R j idx hR
        cases c with | mk R' t' m' => dsimp only at hR; subst hR; rw [hty ⟨_, t', m'⟩]; rfl
      -- Generating equality relation on P from T's constraints
      let EqStep : P → P → Prop := fun p₁ p₂ ↦
        ∃ c : Constraint T,
          (∃ (j : Fin k) (S : Finset (Fin (j.1 + 1))) (hR : c.rel = .tupleEq j S)
              (s₁ s₂ : Fin (j.1 + 1)),
              s₁ ∈ S ∧ s₂ ∈ S ∧
              p₁ = ⟨c.tuple (hR ▸ (0 : Fin 1)), (hty0_tEq c j S hR).symm ▸ s₁⟩ ∧
              p₂ = ⟨c.tuple (hR ▸ (0 : Fin 1)), (hty0_tEq c j S hR).symm ▸ s₂⟩) ∨
          (∃ (j j' : Fin k) (idx : Fin (j'.1 + 1) → Fin (j.1 + 1))
              (hR : c.rel = .tupleProj j j' idx) (s : Fin (j'.1 + 1)),
              p₁ = ⟨c.tuple (hR ▸ (0 : Fin 2)), (hty0_tProj c j j' idx hR).symm ▸ idx s⟩ ∧
              p₂ = ⟨c.tuple (hR ▸ (1 : Fin 2)), (hty1_tProj c j j' idx hR).symm ▸ s⟩) ∨
          (∃ (R : σ.Rel) (S : Finset (Fin (σ.arity R))) (hR : c.rel = .conEq R S)
              (s₁ s₂ : Fin (σ.arity R)),
              s₁ ∈ S ∧ s₂ ∈ S ∧
              p₁ = ⟨c.tuple (hR ▸ (0 : Fin 1)), (hty0_cEq c R S hR).symm ▸ s₁⟩ ∧
              p₂ = ⟨c.tuple (hR ▸ (0 : Fin 1)), (hty0_cEq c R S hR).symm ▸ s₂⟩) ∨
          (∃ (R : σ.Rel) (j : Fin k) (idx : Fin (j.1 + 1) → Fin (σ.arity R))
              (hR : c.rel = .conProj R j idx) (s : Fin (j.1 + 1)),
              p₁ = ⟨c.tuple (hR ▸ (0 : Fin 2)), (hty0_cProj c R j idx hR).symm ▸ idx s⟩ ∧
              p₂ = ⟨c.tuple (hR ▸ (1 : Fin 2)), (hty1_cProj c R j idx hR).symm ▸ s⟩)
      let EqRel := Relation.EqvGen EqStep
      let EqSetoid : Setoid P := ⟨EqRel, Relation.EqvGen.is_equivalence EqStep⟩
      let QCar := Quotient EqSetoid
      have : Fintype QCar := Fintype.ofFinite QCar
      -- Define Q on QCar
      let Q : RelStructure σ QCar := {
        rel := fun R ↦
          Finset.univ.filter fun t : Fin (σ.arity R) → QCar ↦
            ∃ (v : Fin M) (hv : ty v = .inr R),
              t = fun s ↦ Quotient.mk EqSetoid ⟨v, (congrArg starTagArity hv).symm ▸ s⟩
      }
      -- Bijection RelHom T (starStructure X k) ≃ RelHom Q X for any finite X
      have hbij : ∀ {γ : Type} [Fintype γ] (X : RelStructure σ γ),
          Nonempty (RelHom T (starStructure X k) ≃ RelHom Q X) := by
        intro γ _ X
        -- Helper: any f : RelHom T (starStructure X k) respects ty
        have hftag : ∀ (f : RelHom T (starStructure X k)) (v : Fin M),
            starCarrierTag (f v) = ty v := fun f v ↦ by
          obtain ⟨c, i, hci⟩ := hinc v
          rw [← hci, hty c i]
          exact starCarrierTag_eq_forced (f.map_rel c.mem) i
        let gpreFun : RelHom T (starStructure X k) → P → γ := fun f ⟨v, s⟩ ↦
          starCarrierCoord (f v) ((congrArg starTagArity (hftag f v)).symm ▸ s)
        have hcoord_tuple : ∀ (f : RelHom T (starStructure X k)) (v : Fin M) (j : Fin k)
            (t : Fin (j.1 + 1) → γ) (hfv : f v = .tuple j t)
            (h : starTagArity (ty v) = j.1 + 1) (s : Fin (j.1 + 1)),
            gpreFun f ⟨v, h.symm ▸ s⟩ = t s := by
          intro f v j t hfv h s
          dsimp only [gpreFun]
          have ht1 := hftag f v
          generalize hftag f v = ht1'
          generalize f v = fv at hfv ht1' ⊢
          subst hfv
          dsimp only [starCarrierTag] at ht1'
          generalize ty v = tv at ht1' h ⊢
          subst ht1'
          cases h
          rfl
        have hcoord_con : ∀ (f : RelHom T (starStructure X k)) (v : Fin M) (R : σ.Rel)
            (t : Fin (σ.arity R) → γ) (ht : t ∈ X.rel R)
            (hfv : f v = .constraint ⟨R, t, ht⟩)
            (h : starTagArity (ty v) = σ.arity R) (s : Fin (σ.arity R)),
            gpreFun f ⟨v, h.symm ▸ s⟩ = t s := by
          intro f v R t ht hfv h s
          dsimp only [gpreFun]
          generalize hftag f v = ht1'
          generalize f v = fv at hfv ht1' ⊢
          subst hfv
          dsimp only [starCarrierTag] at ht1'
          generalize ty v = tv at ht1' h ⊢
          subst ht1'
          cases h
          rfl
        let toFun : RelHom T (starStructure X k) → RelHom Q X := fun f ↦
          have hgpre : ∀ p₁ p₂, EqRel p₁ p₂ → gpreFun f p₁ = gpreFun f p₂ := by
            intro p₁ p₂ hrel
            induction hrel with
            | rel a b hstep =>
              rcases hstep with ⟨c, hcase⟩
              have hmem := f.map_rel c.mem
              rcases hcase with
                ⟨j, S, hR, s₁, s₂, hs₁, hs₂, rfl, rfl⟩ |
                ⟨j, j', idx, hR, s, rfl, rfl⟩ |
                ⟨R, S, hR, s₁, s₂, hs₁, hs₂, rfl, rfl⟩ |
                ⟨R, j, idx, hR, s, rfl, rfl⟩
              · cases c with | mk R' t' m' =>
                dsimp only at hR; subst hR
                rcases (mem_starStructure_tupleEq X k j S _).1 hmem with ⟨t, h0, heqS⟩
                change f (t' 0) = .tuple j t at h0
                rw [hcoord_tuple f (t' 0) j t h0 (hty0_tEq ⟨.tupleEq j S, t', m'⟩ j S rfl) s₁,
                  hcoord_tuple f (t' 0) j t h0 (hty0_tEq ⟨.tupleEq j S, t', m'⟩ j S rfl) s₂]
                exact heqS s₁ hs₁ s₂ hs₂
              · cases c with | mk R' t' m' =>
                dsimp only at hR; subst hR
                rcases (mem_starStructure_tupleProj X k j j' idx _).1 hmem with ⟨t, h0, h1⟩
                change f (t' 0) = .tuple j t at h0
                change f (t' 1) = .tuple j' (t ∘ idx) at h1
                rw [hcoord_tuple f (t' 0) j t h0
                    (hty0_tProj ⟨.tupleProj j j' idx, t', m'⟩ j j' idx rfl) (idx s),
                  hcoord_tuple f (t' 1) j' (t ∘ idx) h1
                    (hty1_tProj ⟨.tupleProj j j' idx, t', m'⟩ j j' idx rfl) s]
                rfl
              · cases c with | mk R' t' m' =>
                dsimp only at hR; subst hR
                rcases (mem_starStructure_conEq X k R S _).1 hmem with ⟨t, ht, h0, heqS⟩
                change f (t' 0) = .constraint ⟨R, t, ht⟩ at h0
                rw [hcoord_con f (t' 0) R t ht h0 (hty0_cEq ⟨.conEq R S, t', m'⟩ R S rfl) s₁,
                  hcoord_con f (t' 0) R t ht h0 (hty0_cEq ⟨.conEq R S, t', m'⟩ R S rfl) s₂]
                exact heqS s₁ hs₁ s₂ hs₂
              · cases c with | mk R' t' m' =>
                dsimp only at hR; subst hR
                rcases (mem_starStructure_conProj X k R j idx _).1 hmem with ⟨t, ht, h0, h1⟩
                change f (t' 0) = .constraint ⟨R, t, ht⟩ at h0
                change f (t' 1) = .tuple j (t ∘ idx) at h1
                rw [hcoord_con f (t' 0) R t ht h0
                    (hty0_cProj ⟨.conProj R j idx, t', m'⟩ R j idx rfl) (idx s),
                  hcoord_tuple f (t' 1) j (t ∘ idx) h1
                    (hty1_cProj ⟨.conProj R j idx, t', m'⟩ R j idx rfl) s]
                rfl
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
          { toFun := Quotient.lift (gpreFun f) hgpre
            map_rel := fun {R} {t} ht ↦ by
              simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              rcases ht with ⟨v, hv, rfl⟩
              have hfv := hftag f v
              rw [hv] at hfv
              cases hf : f v with
              | tuple j u => simp [hf, starCarrierTag] at hfv
              | constraint cX =>
                rcases cX with ⟨R', t', ht'⟩
                simp only [hf, starCarrierTag, Sum.inr.injEq] at hfv
                subst hfv
                have heq : (fun s : Fin (σ.arity R') ↦
                    gpreFun f ⟨v, (congrArg starTagArity hv).symm ▸ s⟩) = t' :=
                  funext fun s ↦ hcoord_con f v R' t' ht' hf (congrArg starTagArity hv) s
                change (fun s : Fin (σ.arity R') ↦
                    gpreFun f ⟨v, (congrArg starTagArity hv).symm ▸ s⟩) ∈ X.rel R'
                rw [heq]; exact ht' }
        let invFun : RelHom Q X → RelHom T (starStructure X k) := fun g ↦
          { toFun := fun v ↦
              match htv : ty v with
              | .inl j => .tuple j fun s ↦
                  g (Quotient.mk EqSetoid ⟨v, (congrArg starTagArity htv).symm ▸ s⟩)
              | .inr R => .constraint ⟨R,
                  fun s ↦ g (Quotient.mk EqSetoid ⟨v, (congrArg starTagArity htv).symm ▸ s⟩),
                  g.map_rel (by
                    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨v, htv, rfl⟩)⟩
            map_rel := fun {Rs} {u} hu ↦ by
              let c : Constraint T := ⟨Rs, u, hu⟩
              cases Rs with
              | tupleEq j S =>
                rw [mem_starStructure_tupleEq]
                have hv0 : ty (u 0) = .inl j := hty c 0
                refine ⟨fun s ↦
                    g (Quotient.mk EqSetoid ⟨u 0, (congrArg starTagArity hv0).symm ▸ s⟩),
                  ?_, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
                · dsimp only [Function.comp_apply]; split
                  · rename_i j' h'
                    have hj : j' = j := Sum.inl.inj (h'.symm.trans hv0)
                    subst hj; rfl
                  · rename_i R' h'; exact absurd (h'.symm.trans hv0) (by simp)
                · exact congrArg g (@Quotient.sound P EqSetoid _ _
                    (Relation.EqvGen.rel (r := EqStep) _ _
                      ⟨c, Or.inl ⟨j, S, rfl, s₁, s₂, hs₁, hs₂, rfl, rfl⟩⟩))
              | tupleProj j j' idx =>
                rw [mem_starStructure_tupleProj]
                have hv0 : ty (u 0) = .inl j := hty c 0
                have hv1 : ty (u 1) = .inl j' := hty c 1
                refine ⟨fun s ↦
                    g (Quotient.mk EqSetoid ⟨u 0, (congrArg starTagArity hv0).symm ▸ s⟩),
                  ?_, ?_⟩
                · dsimp only [Function.comp_apply]; split
                  · rename_i j₁ h'
                    have hj : j₁ = j := Sum.inl.inj (h'.symm.trans hv0)
                    subst j₁; rfl
                  · rename_i R' h'; exact absurd (h'.symm.trans hv0) (by simp)
                · dsimp only [Function.comp_apply]; split
                  · rename_i j₁ h'
                    have hj : j₁ = j' := Sum.inl.inj (h'.symm.trans hv1)
                    subst j₁
                    congr 1; funext s; congr 1
                    exact (@Quotient.sound P EqSetoid _ _
                      (Relation.EqvGen.rel (r := EqStep) _ _
                        ⟨c, Or.inr (Or.inl ⟨j, j', idx, rfl, s, rfl, rfl⟩)⟩)).symm
                  · rename_i R' h'; exact absurd (h'.symm.trans hv1) (by simp)
              | conEq R S =>
                rw [mem_starStructure_conEq]
                have hv0 : ty (u 0) = .inr R := hty c 0
                refine ⟨fun s ↦
                    g (Quotient.mk EqSetoid ⟨u 0, (congrArg starTagArity hv0).symm ▸ s⟩),
                  g.map_rel (by
                    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨u 0, hv0, rfl⟩),
                  ?_, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
                · dsimp only [Function.comp_apply]; split
                  · rename_i j' h'; exact absurd (h'.symm.trans hv0) (by simp)
                  · rename_i R' h'
                    have hR : R' = R := Sum.inr.inj (h'.symm.trans hv0)
                    subst hR; rfl
                · exact congrArg g (@Quotient.sound P EqSetoid _ _
                    (Relation.EqvGen.rel (r := EqStep) _ _
                      ⟨c, Or.inr (Or.inr (Or.inl ⟨R, S, rfl, s₁, s₂, hs₁, hs₂, rfl, rfl⟩))⟩))
              | conProj R j idx =>
                rw [mem_starStructure_conProj]
                have hv0 : ty (u 0) = .inr R := hty c 0
                have hv1 : ty (u 1) = .inl j := hty c 1
                refine ⟨fun s ↦
                    g (Quotient.mk EqSetoid ⟨u 0, (congrArg starTagArity hv0).symm ▸ s⟩),
                  g.map_rel (by
                    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨u 0, hv0, rfl⟩),
                  ?_, ?_⟩
                · dsimp only [Function.comp_apply]; split
                  · rename_i j' h'; exact absurd (h'.symm.trans hv0) (by simp)
                  · rename_i R' h'
                    have hR : R' = R := Sum.inr.inj (h'.symm.trans hv0)
                    subst hR; rfl
                · dsimp only [Function.comp_apply]; split
                  · rename_i j₁ h'
                    have hj : j₁ = j := Sum.inl.inj (h'.symm.trans hv1)
                    subst j₁
                    congr 1; funext s; congr 1
                    exact (@Quotient.sound P EqSetoid _ _
                      (Relation.EqvGen.rel (r := EqStep) _ _
                        ⟨c, Or.inr (Or.inr (Or.inr ⟨R, j, idx, rfl, s, rfl, rfl⟩))⟩)).symm
                  · rename_i R' h'; exact absurd (h'.symm.trans hv1) (by simp) }
        refine ⟨{ toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }⟩
        · intro f; ext v
          dsimp only [toFun, invFun]
          have hfv := hftag f v
          split
          · rename_i j htv
            rw [htv] at hfv
            cases hf : f v with
            | tuple j' t' =>
              simp only [hf, starCarrierTag, Sum.inl.injEq] at hfv
              subst hfv; change _ = f v; rw [hf]; congr 1; funext s
              exact hcoord_tuple f v j' t' hf (congrArg starTagArity htv) s
            | constraint c' => simp [hf, starCarrierTag] at hfv
          · rename_i R htv
            rw [htv] at hfv
            cases hf : f v with
            | tuple j' t' => simp [hf, starCarrierTag] at hfv
            | constraint c' =>
              rcases c' with ⟨R', t', ht'⟩
              simp only [hf, starCarrierTag, Sum.inr.injEq] at hfv
              subst hfv; change _ = f v; rw [hf]; congr 1
              refine Constraint.ext rfl (heq_of_eq (funext fun s ↦ ?_))
              exact hcoord_con f v R' t' ht' hf (congrArg starTagArity htv) s
        · intro g; ext q
          refine Quotient.inductionOn q fun ⟨v, s⟩ ↦ ?_
          change gpreFun (invFun g) ⟨v, s⟩ = g (Quotient.mk EqSetoid ⟨v, s⟩)
          have hcast : ∀ {m n : ℕ} (h : m = n) (x : Fin m), h.symm ▸ (h ▸ x) = x := by
            rintro m _ rfl x; rfl
          cases htv : ty v with
          | inl j =>
            have hEq : invFun g v = .tuple j fun s₀ ↦
                g (Quotient.mk EqSetoid ⟨v, (congrArg starTagArity htv).symm ▸ s₀⟩) := by
              change (match h : ty v with
                | .inl j' => StarCarrier.tuple j' fun s₀ ↦
                    g (Quotient.mk EqSetoid ⟨v, (congrArg starTagArity h).symm ▸ s₀⟩)
                | .inr R' => StarCarrier.constraint ⟨R',
                    fun s₀ ↦ g (Quotient.mk EqSetoid ⟨v, (congrArg starTagArity h).symm ▸ s₀⟩),
                    g.map_rel (by
                      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨v, h, rfl⟩)⟩) = _
              split
              · rename_i j' h'
                have hj : j' = j := Sum.inl.inj (h'.symm.trans htv)
                subst j'; rfl
              · rename_i R' h'; exact absurd (h'.symm.trans htv) (by simp)
            have hty_len : starTagArity (ty v) = j.1 + 1 := congrArg starTagArity htv
            have h1 := hcoord_tuple (invFun g) v j _ hEq hty_len (hty_len ▸ s)
            change gpreFun (invFun g) ⟨v, hty_len.symm ▸ (hty_len ▸ s)⟩ =
              g (Quotient.mk EqSetoid ⟨v, hty_len.symm ▸ (hty_len ▸ s)⟩) at h1
            rw [hcast hty_len s] at h1
            exact h1
          | inr R =>
            have hqmem : (fun s₀ : Fin (σ.arity R) ↦
                Quotient.mk EqSetoid ⟨v, (congrArg starTagArity htv).symm ▸ s₀⟩) ∈ Q.rel R :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, v, htv, rfl⟩
            have hmemR : (fun s₀ : Fin (σ.arity R) ↦ g (Quotient.mk EqSetoid
                ⟨v, (congrArg starTagArity htv).symm ▸ s₀⟩)) ∈ X.rel R :=
              g.map_rel hqmem
            have hEq : invFun g v = .constraint ⟨R, fun s₀ ↦
                g (Quotient.mk EqSetoid ⟨v, (congrArg starTagArity htv).symm ▸ s₀⟩), hmemR⟩ := by
              change (match h : ty v with
                | .inl j' => StarCarrier.tuple j' fun s₀ ↦
                    g (Quotient.mk EqSetoid ⟨v, (congrArg starTagArity h).symm ▸ s₀⟩)
                | .inr R' => StarCarrier.constraint ⟨R',
                    fun s₀ ↦ g (Quotient.mk EqSetoid ⟨v, (congrArg starTagArity h).symm ▸ s₀⟩),
                    g.map_rel (by
                      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨v, h, rfl⟩)⟩) = _
              split
              · rename_i j' h'; exact absurd (h'.symm.trans htv) (by simp)
              · rename_i R' h'
                have hR : R' = R := Sum.inr.inj (h'.symm.trans htv)
                subst R'; rfl
            have hty_len : starTagArity (ty v) = σ.arity R := congrArg starTagArity htv
            have h1 := hcoord_con (invFun g) v R _ hmemR hEq hty_len (hty_len ▸ s)
            change gpreFun (invFun g) ⟨v, hty_len.symm ▸ (hty_len ▸ s)⟩ =
              g (Quotient.mk EqSetoid ⟨v, hty_len.symm ▸ (hty_len ▸ s)⟩) at h1
            rw [hcast hty_len s] at h1
            exact h1
      -- Build a tree decomposition of Q of width < k indexed by factorGraph T!
      let bagV : Fin M → Finset QCar := fun v ↦
        Finset.univ.image fun s : Fin (starTagArity (ty v)) ↦ Quotient.mk EqSetoid ⟨v, s⟩
      let bagFG : (Fin M ⊕ Constraint T) → Finset QCar
        | .inl v => bagV v
        | .inr c => bagV (c.tuple ⟨0, (starSignature σ k).arity_pos c.rel⟩)
      have hbag_card : ∀ u : Fin M ⊕ Constraint T, (bagFG u).card ≤ k := by
        rintro (v | c)
        · exact (Finset.card_image_le).trans (by simpa using starTagArity_le har (ty v))
        · exact (Finset.card_image_le).trans (by
            simpa using starTagArity_le har
              (ty (c.tuple ⟨0, (starSignature σ k).arity_pos c.rel⟩)))
      have hbag_preconn : ∀ q : QCar,
          ((factorGraph T).induce {u | q ∈ bagFG u}).Preconnected := by
        intro q ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
        -- Step from any node u with q ∈ bagFG u to some .inl v with q ∈ bagV v
        have htoV : ∀ (u : Fin M ⊕ Constraint T) (hu : q ∈ bagFG u),
            ∃ (v : Fin M) (hv : q ∈ bagV v),
              ((factorGraph T).induce {x | q ∈ bagFG x}).Reachable ⟨u, hu⟩ ⟨.inl v, hv⟩ := by
          rintro (v | c) hu
          · exact ⟨v, hu, SimpleGraph.Reachable.refl _⟩
          · refine ⟨c.tuple ⟨0, (starSignature σ k).arity_pos c.rel⟩, hu, ?_⟩
            exact SimpleGraph.Adj.reachable
              ((factorGraph_adj_inr_inl T c _).2 ⟨⟨0, (starSignature σ k).arity_pos c.rel⟩, rfl⟩)
        obtain ⟨v₁, hv₁, hr₁⟩ := htoV u₁ hu₁
        obtain ⟨v₂, hv₂, hr₂⟩ := htoV u₂ hu₂
        rcases Finset.mem_image.1 hv₁ with ⟨s₁, _, hq₁⟩
        rcases Finset.mem_image.1 hv₂ with ⟨s₂, _, hq₂⟩
        have heqrel : EqRel ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ :=
          Quotient.exact (hq₁.trans hq₂.symm)
        have hstep_reach : ∀ {p₁ p₂ : P}, EqRel p₁ p₂ →
            ∀ (hp₁ : q ∈ bagV p₁.1) (hp₂ : q ∈ bagV p₂.1),
              Quotient.mk EqSetoid p₁ = q →
              ((factorGraph T).induce {x | q ∈ bagFG x}).Reachable ⟨.inl p₁.1, hp₁⟩
                ⟨.inl p₂.1, hp₂⟩ := by
          intro p₁ p₂ hrel
          induction hrel with
          | rel a b hstep =>
            intro ha hb hqa
            rcases hstep with ⟨c, hcase⟩
            rcases hcase with
              ⟨j, S, hR, i₁, i₂, _, _, rfl, rfl⟩ |
              ⟨j, j', idx, hR, s, rfl, rfl⟩ |
              ⟨R, S, hR, i₁, i₂, _, _, rfl, rfl⟩ |
              ⟨R, j, idx, hR, s, rfl, rfl⟩
            · exact SimpleGraph.Reachable.refl _
            · have h0eq : c.tuple (hR ▸ (0 : Fin 2)) =
                  c.tuple ⟨0, (starSignature σ k).arity_pos c.rel⟩ := by
                cases c with | mk R' t' m' => dsimp only at hR; subst hR; rfl
              have hc_mem : q ∈ bagFG (.inr c) := by
                dsimp only [bagFG]; rw [← h0eq]; exact ha
              have hadj0 : ((factorGraph T).induce {x | q ∈ bagFG x}).Adj
                  ⟨.inl (c.tuple (hR ▸ (0 : Fin 2))), ha⟩ ⟨.inr c, hc_mem⟩ :=
                (factorGraph_adj_inl_inr T _ c).2 ⟨hR ▸ (0 : Fin 2), rfl⟩
              have hadj1 : ((factorGraph T).induce {x | q ∈ bagFG x}).Adj
                  ⟨.inr c, hc_mem⟩ ⟨.inl (c.tuple (hR ▸ (1 : Fin 2))), hb⟩ :=
                (factorGraph_adj_inr_inl T c _).2 ⟨hR ▸ (1 : Fin 2), rfl⟩
              exact hadj0.reachable.trans hadj1.reachable
            · exact SimpleGraph.Reachable.refl _
            · have h0eq : c.tuple (hR ▸ (0 : Fin 2)) =
                  c.tuple ⟨0, (starSignature σ k).arity_pos c.rel⟩ := by
                cases c with | mk R' t' m' => dsimp only at hR; subst hR; rfl
              have hc_mem : q ∈ bagFG (.inr c) := by
                dsimp only [bagFG]; rw [← h0eq]; exact ha
              have hadj0 : ((factorGraph T).induce {x | q ∈ bagFG x}).Adj
                  ⟨.inl (c.tuple (hR ▸ (0 : Fin 2))), ha⟩ ⟨.inr c, hc_mem⟩ :=
                (factorGraph_adj_inl_inr T _ c).2 ⟨hR ▸ (0 : Fin 2), rfl⟩
              have hadj1 : ((factorGraph T).induce {x | q ∈ bagFG x}).Adj
                  ⟨.inr c, hc_mem⟩ ⟨.inl (c.tuple (hR ▸ (1 : Fin 2))), hb⟩ :=
                (factorGraph_adj_inr_inl T c _).2 ⟨hR ▸ (1 : Fin 2), rfl⟩
              exact hadj0.reachable.trans hadj1.reachable
          | refl _ => intro _ _ _; exact SimpleGraph.Reachable.refl _
          | symm a b hab ih =>
            intro hb ha hqb
            exact (ih ha hb ((Quotient.sound hab).trans hqb)).symm
          | trans a b c hab hbc ih₁ ih₂ =>
            intro ha hc hqa
            have hqb : Quotient.mk EqSetoid b = q := (Quotient.sound hab).symm.trans hqa
            have hb : q ∈ bagV b.1 := Finset.mem_image.2 ⟨b.2, Finset.mem_univ _, hqb⟩
            exact (ih₁ ha hb hqa).trans (ih₂ hb hc hqb)
        exact hr₁.trans ((hstep_reach heqrel hv₁ hv₂ hq₁).trans hr₂.symm)
      -- Reindex Q and its tree decomposition to Fin types
      let eQ0 := Fintype.equivFin QCar
      let Q' := Q.reindex eQ0
      let isoQ := Q.reindexIso eQ0
      let eQ := isoQ.toEquiv
      let eFG := Fintype.equivFin (Fin M ⊕ Constraint T)
      let D : TreeDecomposition Q' (Fin (Fintype.card (Fin M ⊕ Constraint T))) := {
        tree := SimpleGraph.comap eFG.symm (factorGraph T)
        isTree := by
          let iso : factorGraph T ≃g SimpleGraph.comap eFG.symm (factorGraph T) :=
            { toEquiv := eFG
              map_rel_iff' := by intro x y; simp [SimpleGraph.comap] }
          exact ⟨iso.connected_iff.1 hT_tree.1, fun u w hw ↦
            hT_tree.2 (w.map iso.symm.toHom) (hw.map iso.symm.injective)⟩
        bag := fun idx ↦ (bagFG (eFG.symm idx)).image eQ
        exists_mem_bag := fun q' ↦ by
          generalize hq : eQ.symm q' = q0
          refine Quotient.inductionOn q0 (fun ⟨v, s⟩ hq ↦ ?_) hq
          refine ⟨eFG (.inl v), Finset.mem_image.2 ⟨Quotient.mk EqSetoid ⟨v, s⟩, ?_, ?_⟩⟩
          · rw [eFG.symm_apply_apply]
            exact Finset.mem_image.2 ⟨s, Finset.mem_univ s, rfl⟩
          · rw [← hq, eQ.apply_symm_apply]
        exists_constraint_mem_bag := fun cQ' ↦ by
          have hmem : (eQ.symm ∘ cQ'.tuple) ∈ Q.rel cQ'.rel :=
            isoQ.map_rel_iff.1 (by
              have heq : (eQ ∘ (eQ.symm ∘ cQ'.tuple)) = cQ'.tuple :=
                funext fun i ↦ eQ.apply_symm_apply (cQ'.tuple i)
              change (eQ ∘ (eQ.symm ∘ cQ'.tuple)) ∈ Q'.rel cQ'.rel
              rw [heq]; exact cQ'.mem)
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨v, hv, htu⟩
          refine ⟨eFG (.inl v), fun i ↦ ?_⟩
          rw [eFG.symm_apply_apply]
          refine Finset.mem_image.2 ⟨eQ.symm (cQ'.tuple i), ?_, eQ.apply_symm_apply _⟩
          have hi := congrFun htu i
          dsimp only [Function.comp_apply] at hi
          rw [hi]
          exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
        preconnected_bag := fun q' ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ by
          have hmem_iff : ∀ u,
              q' ∈ (bagFG (eFG.symm u)).image eQ ↔ eQ.symm q' ∈ bagFG (eFG.symm u) := by
            intro u
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨q, hq, hEq⟩
              rw [← hEq, eQ.symm_apply_apply]; exact hq
            · intro hq; exact ⟨eQ.symm q', hq, eQ.apply_symm_apply q'⟩
          obtain ⟨w⟩ := hbag_preconn (eQ.symm q')
            ⟨eFG.symm u₁, (hmem_iff u₁).1 hu₁⟩ ⟨eFG.symm u₂, (hmem_iff u₂).1 hu₂⟩
          let mapNode : {x : Fin M ⊕ Constraint T // eQ.symm q' ∈ bagFG x} →
              {u : Fin (Fintype.card (Fin M ⊕ Constraint T)) //
                q' ∈ (bagFG (eFG.symm u)).image eQ} := fun x ↦
            ⟨eFG x.1, (hmem_iff (eFG x.1)).2 (by rw [eFG.symm_apply_apply]; exact x.2)⟩
          let hom : (factorGraph T).induce {x | eQ.symm q' ∈ bagFG x} →g
              (SimpleGraph.comap eFG.symm (factorGraph T)).induce
                {u | q' ∈ (bagFG (eFG.symm u)).image eQ} :=
            ⟨mapNode, fun {x y} h ↦ by
              change (factorGraph T).Adj (eFG.symm (eFG x.1)) (eFG.symm (eFG y.1))
              simpa using h⟩
          have hw' := (w.map hom).reachable
          change ((SimpleGraph.comap eFG.symm (factorGraph T)).induce
            {u | q' ∈ (bagFG (eFG.symm u)).image eQ}).Reachable
            (mapNode ⟨eFG.symm u₁, (hmem_iff u₁).1 hu₁⟩)
            (mapNode ⟨eFG.symm u₂, (hmem_iff u₂).1 hu₂⟩) at hw'
          have h1 : mapNode ⟨eFG.symm u₁, (hmem_iff u₁).1 hu₁⟩ = ⟨u₁, hu₁⟩ :=
            Subtype.ext (eFG.apply_symm_apply u₁)
          have h2 : mapNode ⟨eFG.symm u₂, (hmem_iff u₂).1 hu₂⟩ = ⟨u₂, hu₂⟩ :=
            Subtype.ext (eFG.apply_symm_apply u₂)
          rw [h1, h2] at hw'; exact hw'
      }
      have hQ'_tw : HasTreewidthLt Q' k := by
        refine hasTreewidthLt_iff.2 ⟨_, D, ?_⟩
        rw [TreeDecomposition.width_lt_iff _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)]
        intro idx
        exact Finset.card_image_le.trans (hbag_card (eFG.symm idx))
      obtain ⟨eA⟩ := hbij A
      obtain ⟨eB⟩ := hbij B
      rw [homCount_eq_card, Nat.card_congr eA, homCount_eq_card, Nat.card_congr eB,
        ← homCount_eq_card, ← homCount_eq_card]
      rw [homCount_congr_left isoQ A, homCount_congr_left isoQ B]
      exact hTW _ Q' hQ'_tw
    · -- Incompatible tags: no homomorphism into any star structure exists!
      push Not at hcompat
      rcases hcompat with ⟨c₁, c₂, i₁, i₂, htu, hne⟩
      have hzero : ∀ {γ : Type} [Fintype γ] (X : RelStructure σ γ),
          homCount T (starStructure X k) = 0 := fun X ↦ by
        rw [homCount_eq_card]
        refine Nat.card_congr
          { toFun := fun f ↦ by
              have h1 := starCarrierTag_eq_forced (f.map_rel c₁.mem) i₁
              have h2 := starCarrierTag_eq_forced (f.map_rel c₂.mem) i₂
              dsimp only [Function.comp_apply] at h1 h2
              rw [htu] at h1
              exact (hne (h1.symm.trans h2)).elim
            invFun := fun x : PEmpty.{1} ↦ x.elim
            left_inv := fun f ↦ by
              have h1 := starCarrierTag_eq_forced (f.map_rel c₁.mem) i₁
              have h2 := starCarrierTag_eq_forced (f.map_rel c₂.mem) i₂
              dsimp only [Function.comp_apply] at h1 h2
              rw [htu] at h1
              exact (hne (h1.symm.trans h2)).elim
            right_inv := fun x : PEmpty.{1} ↦ x.elim } |>.trans (by simp)
      rw [hzero A, hzero B]


end Papers.lipics_mfcs_2021_27
