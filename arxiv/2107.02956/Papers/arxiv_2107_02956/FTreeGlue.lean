module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Butti, Victor Dalmau, "Fractional
   homomorphism, Weisfeiler-Leman invariance, and the Sherali-Adams hierarchy for the Constraint
   Satisfaction Problem", arXiv:2107.02956, https://arxiv.org/abs/2107.02956. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02956.FTreeBasic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Factor Tree Gluing Combinators

Defines the elementary factor tree constructions used in Lemma `le:homtopartition` (Claims 6–9) and
Theorem `le:digraph` `(4) → (3)`: the single-vertex structure `singleVertexStruct`, the
single-constraint structure `singleConstraintStruct`, and the root-glued structure `glueAtStruct`,
together with proofs that they preserve `IsFTree` and multiply pointed homomorphism counts.

## Main definitions

* `singleVertexStruct`: single-vertex `σ`-structure with no constraints.
* `singleConstraintStruct`, `singleConstraintConstr`: single-constraint ftree on the image of a
  tuple.
* `glueAtStruct`, `glueLeftHom`, `glueRightHom`: gluing a rooted structure onto a vertex of another.

## Main results

* `isFTree_singleVertexStruct`, `homCountPointed_singleVertexStruct`
* `isFTree_singleConstraintStruct`, `homCountPointedConstraint_singleConstraintStruct`
* `isFTree_glueAtStruct`, `homCountPointed_glueAtStruct`,
  `homCountPointedConstraint_glueAtStruct`
-/

public section

namespace Papers.arxiv_2107_02956

universe u v w

/-! ### Single-vertex and single-constraint factor trees -/

/-- The single-vertex `σ`-structure with no constraints. -/
def singleVertexStruct (σ : RelSig.{u}) : RelStruct σ (Fin 1) where
  rel _ := ∅

/-- `singleVertexStruct σ` is an ftree. -/
theorem isFTree_singleVertexStruct (σ : RelSig.{u}) : IsFTree (singleVertexStruct σ) := by
  have hemptyC : IsEmpty (Constraint (singleVertexStruct σ)) :=
    ⟨fun ⟨_, ⟨_, ht⟩⟩ ↦ Finset.notMem_empty _ ht⟩
  refine (isFTree_iff _).2 ⟨@SimpleGraph.Connected.mk _ _ (fun u v ↦ ?_) ⟨.inl 0⟩, fun v c hc ↦ ?_⟩
  · cases u with
    | inl a => cases v with
      | inl b =>
        have : a = b := Subsingleton.elim a b
        subst this; exact SimpleGraph.Reachable.refl _
      | inr c => exact isEmptyElim c
    | inr c => exact isEmptyElim c
  · exfalso
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ u _ hadj _ =>
      cases v with
      | inl _ =>
        cases u with
        | inl _ => exact not_factorGraph_adj_inl_inl _ _ _ hadj
        | inr c => exact isEmptyElim c
      | inr c => exact isEmptyElim c

/-- Every vertex of `D` has exactly `1` pointed homomorphism from `singleVertexStruct σ`. -/
theorem homCountPointed_singleVertexStruct {σ : RelSig.{u}} {δ : Type w}
    (D : RelStruct σ δ) (d : δ) :
    homCountPointed (singleVertexStruct σ) 0 D d = 1 := by
  rw [homCountPointed_eq_card, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun ⟨h₁, ht₁⟩ ⟨h₂, ht₂⟩ ↦ Subtype.ext (by
      ext x
      change h₁ x = h₂ x
      rw [Fin.eq_zero x, ht₁, ht₂])⟩,
    ⟨⟨{ toFun := fun _ ↦ d, map_rel' := fun _ _ ht ↦ (Finset.notMem_empty _ ht).elim }, rfl⟩⟩⟩

/-- The single-constraint ftree on the image `{a | ∃ i, t i = a}` of a tuple `t`. -/
noncomputable def singleConstraintStruct {σ : RelSig.{u}} {α : Type v}
    (R : σ.Rel) (t : Fin (σ.arity R) → α) :
    RelStruct σ {a : α // ∃ i : Fin (σ.arity R), t i = a} where
  rel R' := by
    classical
    exact if h : R' = R then
      {fun i ↦ ⟨t (Fin.cast (congrArg σ.arity h) i), ⟨Fin.cast (congrArg σ.arity h) i, rfl⟩⟩}
    else ∅

/-- The unique constraint of `singleConstraintStruct R t`. -/
noncomputable def singleConstraintConstr {σ : RelSig.{u}} {α : Type v}
    (R : σ.Rel) (t : Fin (σ.arity R) → α) :
    Constraint (singleConstraintStruct R t) :=
  Constraint.mk R (fun i ↦ ⟨t i, ⟨i, rfl⟩⟩) (by
    classical
    unfold singleConstraintStruct
    dsimp only
    simp only [↓reduceDIte, Finset.mem_singleton]
    rfl)

/-- The relation symbol of `singleConstraintConstr R t` is `R`. -/
@[simp] theorem singleConstraintConstr_sym {σ : RelSig.{u}} {α : Type v}
    (R : σ.Rel) (t : Fin (σ.arity R) → α) :
    (singleConstraintConstr R t).sym = R := by
  unfold singleConstraintConstr
  rfl

/-- The tuple of `singleConstraintConstr R t` evaluates to `⟨t i, ⟨i, rfl⟩⟩`. -/
@[simp] theorem singleConstraintConstr_tuple {σ : RelSig.{u}} {α : Type v}
    (R : σ.Rel) (t : Fin (σ.arity R) → α) (i : Fin (σ.arity R)) :
    (singleConstraintConstr R t).tuple (Fin.cast (congrArg σ.arity
      (singleConstraintConstr_sym R t).symm) i) = ⟨t i, ⟨i, rfl⟩⟩ := by
  unfold singleConstraintConstr
  rfl

/-- Every coordinate `t s₀` belongs to `(singleConstraintConstr R t).varFinset`. -/
theorem mem_varFinset_singleConstraintConstr {σ : RelSig.{u}} {α : Type v}
    (R : σ.Rel) (t : Fin (σ.arity R) → α) (s₀ : Fin (σ.arity R)) :
    (⟨t s₀, ⟨s₀, rfl⟩⟩ : {a : α // ∃ i, t i = a}) ∈ (singleConstraintConstr R t).varFinset := by
  rw [Constraint.mem_varFinset_iff]
  exact ⟨Fin.cast (congrArg σ.arity (singleConstraintConstr_sym R t).symm) s₀,
    singleConstraintConstr_tuple R t s₀⟩

/-- Characterization of `CanMapTo` from `singleConstraintStruct R t` rooted at `t s₀`. -/
theorem canMapTo_singleConstraintConstr_iff {σ : RelSig.{u}} {α : Type v} {δ : Type w}
    (R : σ.Rel) (t : Fin (σ.arity R) → α) (s₀ : Fin (σ.arity R))
    {D : RelStruct σ δ} (d : δ) (c' : Constraint D) :
    CanMapTo ⟨t s₀, ⟨s₀, rfl⟩⟩ (singleConstraintConstr R t) d c' ↔
      ∃ hR : R = c'.sym,
        (∀ s s' : Fin (σ.arity R), t s = t s' →
          c'.tuple (Fin.cast (congrArg σ.arity hR) s) =
            c'.tuple (Fin.cast (congrArg σ.arity hR) s')) ∧
        (∀ s : Fin (σ.arity R), t s = t s₀ →
          c'.tuple (Fin.cast (congrArg σ.arity hR) s) = d) := by
  rw [canMapTo_iff]
  unfold singleConstraintConstr
  refine exists_congr fun hR ↦ and_congr ?_ ?_
  · refine forall_congr' fun s ↦ forall_congr' fun s' ↦ ?_
    exact imp_congr Subtype.ext_iff Iff.rfl
  · refine forall_congr' fun s ↦ ?_
    exact imp_congr Subtype.ext_iff Iff.rfl

/-- `singleConstraintStruct R t` is an ftree (star graph centered at its unique constraint). -/
theorem isFTree_singleConstraintStruct {σ : RelSig.{u}} {α : Type v}
    (R : σ.Rel) (t : Fin (σ.arity R) → α) :
    IsFTree (singleConstraintStruct R t) := by
  classical
  let c₀ := singleConstraintConstr R t
  have hc_uniq : ∀ c : Constraint (singleConstraintStruct R t), c = c₀ := by
    rintro ⟨R', ⟨tup, htup⟩⟩
    unfold singleConstraintStruct at htup
    dsimp only at htup
    split_ifs at htup with hR
    · subst hR
      rw [Finset.mem_singleton] at htup
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      exact htup
    · exact (Finset.notMem_empty _ htup).elim
  have hadj_c₀ : ∀ a : {a : α // ∃ i : Fin (σ.arity R), t i = a},
      (factorGraph (singleConstraintStruct R t)).Adj (.inl a) (.inr c₀) := by
    rintro ⟨a, ⟨i, hi⟩⟩
    exact (factorGraph_adj_inl_inr_iff _ _ _).2 ⟨i, Subtype.ext hi⟩
  refine (isFTree_iff _).2 ⟨@SimpleGraph.Connected.mk _ _ ?_ ⟨.inr c₀⟩, fun v cyc hcyc ↦ ?_⟩
  · have hreach : ∀ u, (factorGraph (singleConstraintStruct R t)).Reachable (.inr c₀) u := by
      intro u
      cases u with
      | inl a => exact SimpleGraph.Adj.reachable (hadj_c₀ a).symm
      | inr c => rw [hc_uniq c]
    intro u v
    exact (hreach u).symm.trans (hreach v)
  · cases cyc with
    | nil => exact hcyc.ne_nil rfl
    | @cons _ u₁ _ h₁ p₁ =>
      cases p₁ with
      | nil => exact (factorGraph (singleConstraintStruct R t)).loopless.irrefl _ h₁
      | @cons _ u₂ _ h₂ p₂ =>
        cases p₂ with
        | nil =>
          have hnd := hcyc.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
            List.mem_singleton, Sym2.eq_swap, not_true_eq_false] at hnd
          exact hnd.1
        | @cons _ u₃ _ h₃ p₃ =>
          have hnd := hcyc.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
          cases v with
          | inl a =>
            cases u₁ with
            | inl _ => exact (not_factorGraph_adj_inl_inl _ _ _ h₁).elim
            | inr c₁ =>
              cases u₂ with
              | inr _ => exact (not_factorGraph_adj_inr_inr _ _ _ h₂).elim
              | inl a₂ =>
                cases u₃ with
                | inl _ => exact (not_factorGraph_adj_inl_inl _ _ _ h₃).elim
                | inr c₃ =>
                  have heq : c₁ = c₃ := (hc_uniq c₁).trans (hc_uniq c₃).symm
                  exact hnd.1 (List.mem_cons_of_mem _ (heq ▸ SimpleGraph.Walk.start_mem_support p₃))
          | inr c =>
            cases u₁ with
            | inr _ => exact (not_factorGraph_adj_inr_inr _ _ _ h₁).elim
            | inl a₁ =>
              cases u₂ with
              | inl _ => exact (not_factorGraph_adj_inl_inl _ _ _ h₂).elim
              | inr c₂ =>
                have heq : c₂ = c := (hc_uniq c₂).trans (hc_uniq c).symm
                exact hnd.2.1 (heq ▸ SimpleGraph.Walk.end_mem_support p₃)

/-- Pointed constraint hom count for `singleConstraintStruct`: `1` iff `CanMapTo`, else `0`. -/
theorem homCountPointedConstraint_singleConstraintStruct {σ : RelSig.{u}} {α : Type v} {δ : Type w}
    (R : σ.Rel) (t : Fin (σ.arity R) → α) (s₀ : Fin (σ.arity R))
    (D : RelStruct σ δ) (d : δ) (c' : Constraint D) :
    homCountPointedConstraint (singleConstraintStruct R t) ⟨t s₀, ⟨s₀, rfl⟩⟩
      (singleConstraintConstr R t) D d c' =
    @ite ℕ (CanMapTo ⟨t s₀, ⟨s₀, rfl⟩⟩ (singleConstraintConstr R t) d c')
      (Classical.propDecidable _) 1 0 := by
  classical
  split_ifs with hmap
  · rcases (canMapTo_iff _ _ _ _).1 hmap with ⟨hR, hcompat, hroot⟩
    rw [homCountPointedConstraint_eq_card, Nat.card_eq_one_iff_unique]
    cases c' with | mk R' tup' =>
    dsimp only [singleConstraintConstr, Constraint.sym_mk, Constraint.sym_sigma] at hR
    subst hR
    let f : {a : α // ∃ i, t i = a} → δ := fun a ↦ tup'.1 a.2.choose
    have hf_t : ∀ i : Fin (σ.arity R), f ⟨t i, ⟨i, rfl⟩⟩ = tup'.1 i := fun i ↦
      hcompat _ i (Subtype.ext (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, t j = t i)))
    have hf_rel : ∀ (R₁ : σ.Rel) (s : Fin (σ.arity R₁) → {a : α // ∃ i, t i = a}),
        s ∈ (singleConstraintStruct R t).rel R₁ → (f ∘ s) ∈ D.rel R₁ := by
      intro R₁ s hs
      unfold singleConstraintStruct at hs
      dsimp only at hs
      split_ifs at hs with hEq
      · subst hEq
        rw [Finset.mem_singleton] at hs
        subst hs
        convert tup'.2 using 1
        ext i
        exact hf_t i
      · exact (Finset.notMem_empty _ hs).elim
    refine ⟨⟨fun ⟨h₁, _, hc₁⟩ ⟨h₂, _, hc₂⟩ ↦ Subtype.ext (by
        ext ⟨a, ⟨i, hi⟩⟩
        have h1 : h₁ ∘ (singleConstraintConstr R t).tuple = tup'.1 :=
          congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hc₁).2)
        have h2 : h₂ ∘ (singleConstraintConstr R t).tuple = tup'.1 :=
          congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hc₂).2)
        have ha : (⟨a, ⟨i, hi⟩⟩ : {a : α // ∃ i, t i = a}) = (singleConstraintConstr R t).tuple i :=
          Subtype.ext hi.symm
        rw [ha]
        exact (congrFun h1 i).trans (congrFun h2 i).symm)⟩,
      ⟨⟨{ toFun := f, map_rel' := hf_rel },
        (hf_t s₀).trans (hroot s₀ rfl),
        Sigma.ext rfl (heq_of_eq (Subtype.ext (funext hf_t)))⟩⟩⟩
  · exact homCountPointedConstraint_eq_zero_of_not_canMapTo _ _ _ _ hmap

/-! ### Root gluing of factor trees -/

/-- Glue a rooted structure `(T₂, t₂)` onto vertex `x₁` of `T₁`, with universe
`τ₁ ⊕ {x : τ₂ // x ≠ t₂}`. -/
noncomputable def glueAtStruct {σ : RelSig.{u}} {τ₁ : Type v} {τ₂ : Type w}
    (T₁ : RelStruct σ τ₁) (x₁ : τ₁) (T₂ : RelStruct σ τ₂) (t₂ : τ₂) :
    RelStruct σ (τ₁ ⊕ {x : τ₂ // x ≠ t₂}) where
  rel R := by
    classical
    let ι₁ : τ₁ → τ₁ ⊕ {x : τ₂ // x ≠ t₂} := Sum.inl
    let ι₂ : τ₂ → τ₁ ⊕ {x : τ₂ // x ≠ t₂} := fun x ↦
      @dite _ (x = t₂) (Classical.propDecidable _) (fun _ ↦ Sum.inl x₁) (fun h ↦ Sum.inr ⟨x, h⟩)
    exact (T₁.rel R).image (fun tup ↦ ι₁ ∘ tup) ∪ (T₂.rel R).image (fun tup ↦ ι₂ ∘ tup)

/-- Left inclusion homomorphism into `glueAtStruct`. -/
noncomputable def glueLeftHom {σ : RelSig.{u}} {τ₁ : Type v} {τ₂ : Type w}
    (T₁ : RelStruct σ τ₁) (x₁ : τ₁) (T₂ : RelStruct σ τ₂) (t₂ : τ₂) :
    RelHom T₁ (glueAtStruct T₁ x₁ T₂ t₂) where
  toFun := Sum.inl
  map_rel' R tup htup := by
    classical
    unfold glueAtStruct
    dsimp only
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ htup)

/-- Right inclusion homomorphism into `glueAtStruct`, sending `t₂ ↦ Sum.inl x₁`. -/
noncomputable def glueRightHom {σ : RelSig.{u}} {τ₁ : Type v} {τ₂ : Type w}
    (T₁ : RelStruct σ τ₁) (x₁ : τ₁) (T₂ : RelStruct σ τ₂) (t₂ : τ₂) :
    RelHom T₂ (glueAtStruct T₁ x₁ T₂ t₂) where
  toFun x :=
    @dite _ (x = t₂) (Classical.propDecidable _) (fun _ ↦ Sum.inl x₁) (fun h ↦ Sum.inr ⟨x, h⟩)
  map_rel' R tup htup := by
    classical
    unfold glueAtStruct
    dsimp only
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ htup)

/-- Application of `glueLeftHom`. -/
@[simp] theorem glueLeftHom_apply {σ : RelSig.{u}} {τ₁ : Type v} {τ₂ : Type w}
    (T₁ : RelStruct σ τ₁) (x₁ : τ₁) (T₂ : RelStruct σ τ₂) (t₂ : τ₂) (a : τ₁) :
    glueLeftHom T₁ x₁ T₂ t₂ a = Sum.inl a := by
  unfold glueLeftHom
  rfl

/-- Application of `glueRightHom` at the glued root `t₂`. -/
@[simp] theorem glueRightHom_apply_self {σ : RelSig.{u}} {τ₁ : Type v} {τ₂ : Type w}
    (T₁ : RelStruct σ τ₁) (x₁ : τ₁) (T₂ : RelStruct σ τ₂) (t₂ : τ₂) :
    glueRightHom T₁ x₁ T₂ t₂ t₂ = Sum.inl x₁ := by
  unfold glueRightHom
  change @dite _ (t₂ = t₂) (Classical.propDecidable _) (fun _ ↦ Sum.inl x₁)
    (fun h ↦ (Sum.inr ⟨t₂, h⟩ : τ₁ ⊕ {x : τ₂ // x ≠ t₂})) = Sum.inl x₁
  simp

/-- Application of `glueRightHom` away from `t₂`. -/
theorem glueRightHom_apply_ne {σ : RelSig.{u}} {τ₁ : Type v} {τ₂ : Type w}
    (T₁ : RelStruct σ τ₁) (x₁ : τ₁) (T₂ : RelStruct σ τ₂) (t₂ : τ₂)
    {a : τ₂} (ha : a ≠ t₂) :
    glueRightHom T₁ x₁ T₂ t₂ a = Sum.inr ⟨a, ha⟩ := by
  unfold glueRightHom
  change @dite _ (a = t₂) (Classical.propDecidable _) (fun _ ↦ Sum.inl x₁)
    (fun h ↦ (Sum.inr ⟨a, h⟩ : τ₁ ⊕ {x : τ₂ // x ≠ t₂})) = Sum.inr ⟨a, ha⟩
  simp [ha]

private lemma lift_cycle_contradiction {σ : RelSig.{u}} {τ₁ : Type v} {τ₂ : Type w}
    {T₁ : RelStruct σ τ₁} {T₂ : RelStruct σ τ₂} (hT₁ : IsFTree T₁)
    (ι : RelHom T₁ T₂) (hι_inj : Function.Injective ι)
    {v : τ₂ ⊕ Constraint T₂} {cyc : (factorGraph T₂).Walk v v} (hcyc : cyc.IsCycle)
    (hpre : ∀ z ∈ cyc.support, ∃ z₁ : τ₁ ⊕ Constraint T₁,
      Sum.map ι ι.mapConstraint z₁ = z) : False := by
  let f : τ₁ ⊕ Constraint T₁ → τ₂ ⊕ Constraint T₂ := Sum.map ι ι.mapConstraint
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | inl x => cases b with
      | inl y => exact congrArg Sum.inl (hι_inj (Sum.inl.inj hab))
      | inr _ => exact (Sum.inl_ne_inr hab).elim
    | inr c => cases b with
      | inl _ => exact (Sum.inr_ne_inl hab).elim
      | inr c' =>
        have hc := Sum.inr.inj hab
        cases c with | mk R₁ s₁ => cases c' with | mk R₂ s₂ =>
        have hR : R₁ = R₂ := (Sigma.mk.inj hc).1
        subst hR
        refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))
        ext i
        exact hι_inj (congrFun (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hc).2)) i)
  have hf_adj : ∀ a b, (factorGraph T₂).Adj (f a) (f b) → (factorGraph T₁).Adj a b := by
    intro a b h
    cases a with
    | inl x => cases b with
      | inl _ => exact (not_factorGraph_adj_inl_inl _ _ _ h).elim
      | inr c =>
        rcases (factorGraph_adj_inl_inr_iff _ _ _).1 h with ⟨i, hi⟩
        exact (factorGraph_adj_inl_inr_iff _ _ _).2 ⟨i, hι_inj hi⟩
    | inr c => cases b with
      | inr _ => exact (not_factorGraph_adj_inr_inr _ _ _ h).elim
      | inl x =>
        rcases (factorGraph_adj_inr_inl_iff _ _ _).1 h with ⟨i, hi⟩
        exact (factorGraph_adj_inr_inl_iff _ _ _).2 ⟨i, hι_inj hi⟩
  have hlift : ∀ {a b : τ₂ ⊕ Constraint T₂} (p : (factorGraph T₂).Walk a b)
      (a' b' : τ₁ ⊕ Constraint T₁) (ha : f a' = a) (hb : f b' = b)
      (hp : ∀ z ∈ p.support, ∃ z', f z' = z),
      ∃ q : (factorGraph T₁).Walk a' b', q.edges.map (Sym2.map f) = p.edges ∧
        q.support.map f = p.support := by
    intro a b p
    induction p with
    | nil =>
      intro a' b' ha hb _
      have : a' = b' := hf_inj (ha.trans hb.symm)
      subst this
      exact ⟨.nil, rfl, by simp [ha]⟩
    | @cons x y z hxy p' ih =>
      intro a' b' ha hb hp
      obtain ⟨y', hy'⟩ := hp y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p'))
      obtain ⟨q', hqe, hqs⟩ := ih y' b' hy' hb (fun w hw ↦ hp w (List.mem_cons_of_mem _ hw))
      have hstep : (factorGraph T₁).Adj a' y' := hf_adj a' y' (ha.symm ▸ hy'.symm ▸ hxy)
      refine ⟨.cons hstep q', ?_, ?_⟩
      · simp [hqe, ha, hy']
      · simp [hqs, ha]
  obtain ⟨v', hv'⟩ := hpre v (SimpleGraph.Walk.start_mem_support cyc)
  obtain ⟨q, hqe, hqs⟩ := hlift cyc v' v' hv' hv' hpre
  have hq_cyc : q.IsCycle := by
    refine ⟨⟨⟨?_,⟩, ?_⟩, ?_⟩
    · have hnd := hcyc.edges_nodup
      rw [← hqe] at hnd
      exact List.Nodup.of_map _ hnd
    · intro hnil
      rw [hnil] at hqe
      cases cyc with
      | nil => exact hcyc.ne_nil rfl
      | cons _ _ => simp at hqe
    · have hnd := hcyc.support_nodup
      have htail : (q.support.map f).tail = q.support.tail.map f := by cases q.support <;> rfl
      rw [← hqs, htail] at hnd
      exact List.Nodup.of_map _ hnd
  exact hT₁.isTree.isAcyclic _ hq_cyc

/-- Gluing two ftrees at a single vertex yields an ftree. -/
theorem isFTree_glueAtStruct {σ : RelSig.{u}} {τ₁ : Type v} {τ₂ : Type w}
    {T₁ : RelStruct σ τ₁} (hT₁ : IsFTree T₁) (x₁ : τ₁)
    {T₂ : RelStruct σ τ₂} (hT₂ : IsFTree T₂) (t₂ : τ₂) :
    IsFTree (glueAtStruct T₁ x₁ T₂ t₂) := by
  classical
  let G := factorGraph (glueAtStruct T₁ x₁ T₂ t₂)
  let ι₁ := glueLeftHom T₁ x₁ T₂ t₂
  let ι₂ := glueRightHom T₁ x₁ T₂ t₂
  let r : (τ₁ ⊕ {x : τ₂ // x ≠ t₂}) ⊕ Constraint (glueAtStruct T₁ x₁ T₂ t₂) := .inl (.inl x₁)
  have hι₂_t₂ : ι₂ t₂ = .inl x₁ := glueRightHom_apply_self T₁ x₁ T₂ t₂
  have hι₂_ne : ∀ (a : τ₂) (ha : a ≠ t₂), ι₂ a = .inr ⟨a, ha⟩ :=
    fun _ ha ↦ glueRightHom_apply_ne T₁ x₁ T₂ t₂ ha
  have hι₁_inj : Function.Injective ι₁ := fun _ _ h ↦ Sum.inl.inj h
  have hι₂_inj : Function.Injective ι₂ := by
    intro a b hab
    by_cases ha : a = t₂ <;> by_cases hb : b = t₂
    · exact ha.trans hb.symm
    · rw [ha, hι₂_t₂, hι₂_ne b hb] at hab; exact (Sum.inl_ne_inr hab).elim
    · rw [hb, hι₂_t₂, hι₂_ne a ha] at hab; exact (Sum.inr_ne_inl hab).elim
    · rw [hι₂_ne a ha, hι₂_ne b hb] at hab
      exact congrArg Subtype.val (Sum.inr.inj hab)
  let f₁ : factorGraph T₁ →g G :=
    { toFun := Sum.map ι₁ ι₁.mapConstraint
      map_rel' := fun {u v} h ↦ by
        cases u with
        | inl a => cases v with
          | inl _ => exact (not_factorGraph_adj_inl_inl _ _ _ h).elim
          | inr c =>
            rcases (factorGraph_adj_inl_inr_iff _ _ _).1 h with ⟨i, hi⟩
            exact (factorGraph_adj_inl_inr_iff _ _ _).2 ⟨i, congrArg ι₁ hi⟩
        | inr c => cases v with
          | inr _ => exact (not_factorGraph_adj_inr_inr _ _ _ h).elim
          | inl a =>
            rcases (factorGraph_adj_inr_inl_iff _ _ _).1 h with ⟨i, hi⟩
            exact (factorGraph_adj_inr_inl_iff _ _ _).2 ⟨i, congrArg ι₁ hi⟩ }
  let f₂ : factorGraph T₂ →g G :=
    { toFun := Sum.map ι₂ ι₂.mapConstraint
      map_rel' := fun {u v} h ↦ by
        cases u with
        | inl a => cases v with
          | inl _ => exact (not_factorGraph_adj_inl_inl _ _ _ h).elim
          | inr c =>
            rcases (factorGraph_adj_inl_inr_iff _ _ _).1 h with ⟨i, hi⟩
            exact (factorGraph_adj_inl_inr_iff _ _ _).2 ⟨i, congrArg ι₂ hi⟩
        | inr c => cases v with
          | inr _ => exact (not_factorGraph_adj_inr_inr _ _ _ h).elim
          | inl a =>
            rcases (factorGraph_adj_inr_inl_iff _ _ _).1 h with ⟨i, hi⟩
            exact (factorGraph_adj_inr_inl_iff _ _ _).2 ⟨i, congrArg ι₂ hi⟩ }
  have hmem_c : ∀ c : Constraint (glueAtStruct T₁ x₁ T₂ t₂),
      (∃ c₁ : Constraint T₁, ι₁.mapConstraint c₁ = c) ∨
      (∃ c₂ : Constraint T₂, ι₂.mapConstraint c₂ = c) := by
    rintro ⟨R, ⟨tup, htup⟩⟩
    unfold glueAtStruct at htup
    dsimp only at htup
    rcases Finset.mem_union.1 htup with h1 | h2
    · rcases Finset.mem_image.1 h1 with ⟨s, hs, rfl⟩
      exact Or.inl ⟨Constraint.mk R s hs, rfl⟩
    · rcases Finset.mem_image.1 h2 with ⟨s, hs, rfl⟩
      exact Or.inr ⟨Constraint.mk R s hs, rfl⟩
  have hreach_r : ∀ u, G.Reachable r u := by
    intro u
    cases u with
    | inl v =>
      cases v with
      | inl a =>
        obtain ⟨p⟩ := hT₁.isTree.connected (.inl x₁) (.inl a)
        exact ⟨p.map f₁⟩
      | inr b =>
        obtain ⟨p⟩ := hT₂.isTree.connected (.inl t₂) (.inl b.1)
        have hp : G.Walk (f₂ (.inl t₂)) (f₂ (.inl b.1)) := p.map f₂
        have hf2_t2 : f₂ (.inl t₂) = r := congrArg Sum.inl hι₂_t₂
        have hf2_b : f₂ (.inl b.1) = .inl (.inr b) := congrArg Sum.inl (hι₂_ne b.1 b.2)
        rw [hf2_t2, hf2_b] at hp
        exact ⟨hp⟩
    | inr c =>
      rcases hmem_c c with ⟨c₁, rfl⟩ | ⟨c₂, rfl⟩
      · obtain ⟨p⟩ := hT₁.isTree.connected (.inl x₁) (.inr c₁)
        exact ⟨p.map f₁⟩
      · obtain ⟨p⟩ := hT₂.isTree.connected (.inl t₂) (.inr c₂)
        have hp : G.Walk (f₂ (.inl t₂)) (f₂ (.inr c₂)) := p.map f₂
        have hf2_t2 : f₂ (.inl t₂) = r := congrArg Sum.inl hι₂_t₂
        rw [hf2_t2] at hp
        exact ⟨hp⟩
  refine (isFTree_iff _).2
    ⟨@SimpleGraph.Connected.mk _ _ (fun u v ↦ (hreach_r u).symm.trans (hreach_r v)) ⟨r⟩,
      fun v cyc hcyc ↦ ?_⟩
  let IsSide1 : (τ₁ ⊕ {x : τ₂ // x ≠ t₂}) ⊕ Constraint (glueAtStruct T₁ x₁ T₂ t₂) → Prop
    | .inl (.inl a) => a ≠ x₁
    | .inl (.inr _) => False
    | .inr c => ∃ c₁ : Constraint T₁, ι₁.mapConstraint c₁ = c ∧ ∃ i, c₁.tuple i ≠ x₁
  let IsSide2 : (τ₁ ⊕ {x : τ₂ // x ≠ t₂}) ⊕ Constraint (glueAtStruct T₁ x₁ T₂ t₂) → Prop
    | .inl (.inl _) => False
    | .inl (.inr _) => True
    | .inr c => ∃ c₂ : Constraint T₂, ι₂.mapConstraint c₂ = c ∧ ∃ i, c₂.tuple i ≠ t₂
  have hdisj12 : ∀ u, ¬(IsSide1 u ∧ IsSide2 u) := by
    rintro (a | c) ⟨h1, h2⟩
    · cases a
      · exact h2
      · exact h1
    · rcases h1 with ⟨c₁, hc₁, _, _⟩
      rcases h2 with ⟨c₂, hc₂, i₂, hi₂⟩
      have heq := hc₁.trans hc₂.symm
      cases c₁ with | mk R₁ s₁ => cases c₂ with | mk R₂ s₂ =>
      have hR : R₁ = R₂ := (Sigma.mk.inj heq).1
      subst hR
      have hfun : ι₁ ∘ s₁.1 = ι₂ ∘ s₂.1 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2)
      have hi := congrFun hfun i₂
      change Sum.inl (s₁.1 i₂) = ι₂ (s₂.1 i₂) at hi
      rw [hι₂_ne (s₂.1 i₂) hi₂] at hi
      exact Sum.inl_ne_inr hi
  have hno_const_in_cyc : ∀ {w : _} (hw : w ∈ cyc.support),
      w = r ∨ IsSide1 w ∨ IsSide2 w := by
    intro w hw
    cases w with
    | inl a =>
      cases a with
      | inl a₁ =>
        by_cases h : a₁ = x₁
        · exact Or.inl (by subst h; rfl)
        · exact Or.inr (Or.inl h)
      | inr b => exact Or.inr (Or.inr trivial)
    | inr c =>
      by_cases hconst : ∀ i, c.tuple i = .inl x₁
      · exfalso
        have hadj_only_r : ∀ u, G.Adj (.inr c) u → u = r := by
          intro u hu
          cases u with
          | inr _ => exact (not_factorGraph_adj_inr_inr _ _ _ hu).elim
          | inl a =>
            rcases (factorGraph_adj_inr_inl_iff _ _ _).1 hu with ⟨i, hi⟩
            rw [hconst i] at hi
            exact congrArg Sum.inl hi.symm
        have hcyc' : (cyc.rotate (.inr c) hw).IsCycle := hcyc.rotate hw
        generalize hcyc'_eq : cyc.rotate (.inr c) hw = cyc' at hcyc'
        cases cyc' with
        | nil => exact hcyc'.ne_nil rfl
        | @cons _ u₁ _ h₁ p₁ =>
          cases p₁ with
          | nil => exact G.loopless.irrefl _ h₁
          | @cons _ u₂ _ h₂ p₂ =>
            have hu₁ : u₁ = r := hadj_only_r u₁ h₁
            subst hu₁
            cases p₂ with
            | nil =>
              have hnd := hcyc'.edges_nodup
              simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
                List.mem_singleton, Sym2.eq_swap, not_true_eq_false] at hnd
              exact hnd.1
            | @cons _ u₃ _ h₃ p₃ =>
              have hpen_r : r ∈ (SimpleGraph.Walk.cons h₃ p₃).support := by
                generalize hrev_eq : (SimpleGraph.Walk.cons h₃ p₃).reverse = rev
                cases rev with
                | nil =>
                  have hlen := congrArg SimpleGraph.Walk.length hrev_eq
                  simp at hlen
                | @cons _ y _ hy q =>
                  have hyr : y = r := hadj_only_r y hy
                  have hmem : y ∈ (SimpleGraph.Walk.cons h₃ p₃).reverse.support := by
                    rw [hrev_eq, SimpleGraph.Walk.support_cons]
                    exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)
                  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hyr] at hmem
                  exact hmem
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hpen_r
              have hr_p3 : r ∈ p₃.support := hpen_r.resolve_left (G.ne_of_adj h₂)
              have hnd := hcyc'.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
              exact hnd.1 (List.mem_cons_of_mem _ hr_p3)
      · push Not at hconst
        rcases hconst with ⟨i₀, hi₀⟩
        rcases hmem_c c with ⟨c₁, rfl⟩ | ⟨c₂, rfl⟩
        · exact Or.inr (Or.inl ⟨c₁, rfl, i₀, fun heq ↦ hi₀ (congrArg Sum.inl heq)⟩)
        · exact Or.inr (Or.inr ⟨c₂, rfl, i₀, fun heq ↦ hi₀ (by
            change ι₂ (c₂.tuple i₀) ≠ .inl x₁ at hi₀
            rw [heq, hι₂_t₂] at hi₀; exact (hi₀ rfl).elim)⟩)
  have hno_cross : ∀ u v, G.Adj u v → ¬(IsSide1 u ∧ IsSide2 v) := by
    intro u v hadj ⟨h1, h2⟩
    cases u with
    | inl a =>
      cases v with
      | inl _ => exact (not_factorGraph_adj_inl_inl _ _ _ hadj).elim
      | inr c =>
        cases a with
        | inr _ => exact h1
        | inl a₁ =>
          rcases h2 with ⟨c₂, rfl, _, _⟩
          rcases (factorGraph_adj_inl_inr_iff _ _ _).1 hadj with ⟨i, hi⟩
          change ι₂ (c₂.tuple i) = Sum.inl a₁ at hi
          by_cases h : c₂.tuple i = t₂
          · rw [h, hι₂_t₂] at hi
            exact h1 (Sum.inl.inj hi).symm
          · rw [hι₂_ne _ h] at hi
            exact Sum.inr_ne_inl hi
    | inr c =>
      cases v with
      | inr _ => exact (not_factorGraph_adj_inr_inr _ _ _ hadj).elim
      | inl b =>
        cases b with
        | inl _ => exact h2
        | inr b₂ =>
          rcases h1 with ⟨c₁, rfl, _, _⟩
          rcases (factorGraph_adj_inr_inl_iff _ _ _).1 hadj with ⟨i, hi⟩
          exact Sum.inl_ne_inr hi
  have hnot_both : ¬((∃ u ∈ cyc.support, IsSide1 u) ∧ (∃ w ∈ cyc.support, IsSide2 w)) := by
    rintro ⟨⟨u, hu, hu1⟩, ⟨w, hw, hw2⟩⟩
    let cyc' := cyc.rotate u hu
    have hcyc' : cyc'.IsCycle := hcyc.rotate hu
    have hw' : w ∈ cyc'.support := (SimpleGraph.Walk.mem_support_rotate_iff cyc u hu).2 hw
    let p₁ := cyc'.takeUntil w hw'
    let p₂ := cyc'.dropUntil w hw'
    have hfirst_r : ∀ {a b : _} (p : G.Walk a b), (∀ z ∈ p.support, z ∈ cyc'.support) →
        IsSide1 a → IsSide2 b → r ∈ p.support := by
      intro a b p hsub ha1 hb2
      induction p with
      | nil => exact (hdisj12 _ ⟨ha1, hb2⟩).elim
      | @cons x y z hxy p' ih =>
        have hy_mem : y ∈ cyc.support :=
          (SimpleGraph.Walk.mem_support_rotate_iff cyc u hu).1 (hsub y (by simp))
        rcases hno_const_in_cyc hy_mem with rfl | hy1 | hy2
        · exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p')
        · exact List.mem_cons_of_mem _ (ih (fun q hq ↦ hsub q (List.mem_cons_of_mem _ hq)) hy1 hb2)
        · exact (hno_cross x y hxy ⟨ha1, hy2⟩).elim
    have hsecond_r : ∀ {a b : _} (p : G.Walk a b), (∀ z ∈ p.support, z ∈ cyc'.support) →
        IsSide2 a → IsSide1 b → r ∈ p.support := by
      intro a b p hsub ha2 hb1
      have hrev := hfirst_r p.reverse
        (fun z hz ↦ hsub z (List.mem_reverse.1 (SimpleGraph.Walk.support_reverse p ▸ hz))) hb1 ha2
      exact List.mem_reverse.1 (SimpleGraph.Walk.support_reverse p ▸ hrev)
    have hr1 : r ∈ p₁.support :=
      hfirst_r p₁ (fun z hz ↦ SimpleGraph.Walk.support_takeUntil_subset_support _ _ hz) hu1 hw2
    have hr2 : r ∈ p₂.support :=
      hsecond_r p₂ (fun z hz ↦ SimpleGraph.Walk.support_dropUntil_subset_support _ _ hz) hw2 hu1
    have hspec : p₁.append p₂ = cyc' := SimpleGraph.Walk.take_spec cyc' hw'
    have hwalk_cons : ∀ {a b : _} (p : G.Walk a b), p.support = a :: p.support.tail := by
      intro a b p; cases p <;> rfl
    have htail_eq : cyc'.support.tail = p₁.support.tail ++ p₂.support.tail := by
      rw [← hspec, SimpleGraph.Walk.support_append, hwalk_cons p₁]
      simp
    have hr_ne_u : r ≠ u := fun h ↦ by subst h; exact hu1 rfl
    have hr_ne_w : r ≠ w := fun h ↦ by subst h; exact hw2
    have hr1_tail : r ∈ p₁.support.tail := by
      rw [hwalk_cons p₁, List.mem_cons] at hr1
      exact hr1.resolve_left hr_ne_u
    have hr2_tail : r ∈ p₂.support.tail := by
      rw [hwalk_cons p₂, List.mem_cons] at hr2
      exact hr2.resolve_left hr_ne_w
    have hnd := hcyc'.support_nodup
    rw [htail_eq, List.nodup_append] at hnd
    exact hnd.2.2 r hr1_tail r hr2_tail rfl
  have hall_1_or_2 :
      (∀ z ∈ cyc.support, z = r ∨ IsSide1 z) ∨ (∀ z ∈ cyc.support, z = r ∨ IsSide2 z) := by
    by_cases h1 : ∃ u ∈ cyc.support, IsSide1 u
    · left
      intro z hz
      rcases hno_const_in_cyc hz with rfl | hz1 | hz2
      · exact Or.inl rfl
      · exact Or.inr hz1
      · exact (hnot_both ⟨h1, ⟨z, hz, hz2⟩⟩).elim
    · right
      intro z hz
      rcases hno_const_in_cyc hz with rfl | hz1 | hz2
      · exact Or.inl rfl
      · exact (h1 ⟨z, hz, hz1⟩).elim
      · exact Or.inr hz2
  rcases hall_1_or_2 with h1 | h2
  · exact lift_cycle_contradiction hT₁ ι₁ hι₁_inj hcyc (fun z hz ↦ by
      rcases h1 z hz with rfl | hz1
      · exact ⟨.inl x₁, rfl⟩
      · cases z with
        | inl a => cases a with
          | inl a₁ => exact ⟨.inl a₁, rfl⟩
          | inr _ => exact hz1.elim
        | inr c => rcases hz1 with ⟨c₁, rfl, _⟩; exact ⟨.inr c₁, rfl⟩)
  · exact lift_cycle_contradiction hT₂ ι₂ hι₂_inj hcyc (fun z hz ↦ by
      rcases h2 z hz with rfl | hz2
      · exact ⟨.inl t₂, congrArg Sum.inl hι₂_t₂⟩
      · cases z with
        | inl a => cases a with
          | inl _ => exact hz2.elim
          | inr b => exact ⟨.inl b.1, congrArg Sum.inl (hι₂_ne b.1 b.2)⟩
        | inr c => rcases hz2 with ⟨c₂, rfl, _⟩; exact ⟨.inr c₂, rfl⟩)

/-- Pointed homomorphism count multiplies under root gluing (`main.tex:1061-1062`). -/
theorem homCountPointed_glueAtStruct {σ : RelSig.{u}} {τ₁ : Type v} {τ₂ : Type w} {δ : Type*}
    (T₁ : RelStruct σ τ₁) (t₁ : τ₁) (T₂ : RelStruct σ τ₂) (t₂ : τ₂)
    (D : RelStruct σ δ) (d : δ) :
    homCountPointed (glueAtStruct T₁ t₁ T₂ t₂) (.inl t₁) D d =
      homCountPointed T₁ t₁ D d * homCountPointed T₂ t₂ D d := by
  classical
  simp only [homCountPointed_eq_card]
  rw [← Nat.card_prod]
  let ι₁ := glueLeftHom T₁ t₁ T₂ t₂
  let ι₂ := glueRightHom T₁ t₁ T₂ t₂
  have hι₂_t₂ : ι₂ t₂ = .inl t₁ := glueRightHom_apply_self T₁ t₁ T₂ t₂
  have hι₂_ne : ∀ (a : τ₂) (ha : a ≠ t₂), ι₂ a = .inr ⟨a, ha⟩ :=
    fun _ ha ↦ glueRightHom_apply_ne T₁ t₁ T₂ t₂ ha
  apply Nat.card_congr
  refine
    { toFun := fun ⟨h, ht⟩ ↦
        (⟨h.comp ι₁, by rw [RelHom.comp_apply, glueLeftHom_apply]; exact ht⟩,
         ⟨h.comp ι₂, by rw [RelHom.comp_apply, hι₂_t₂]; exact ht⟩)
      invFun := fun (⟨h₁, ht₁⟩, ⟨h₂, ht₂⟩) ↦
        ⟨{ toFun := fun
             | .inl a => h₁ a
             | .inr b => h₂ b.1
           map_rel' := fun R tup htup ↦ by
             unfold glueAtStruct at htup; dsimp only at htup
             rcases Finset.mem_union.1 htup with h1 | h2
             · rcases Finset.mem_image.1 h1 with ⟨s, hs, rfl⟩
               exact h₁.map_rel hs
             · rcases Finset.mem_image.1 h2 with ⟨s, hs, rfl⟩
               convert h₂.map_rel hs using 1
               ext i
               change (match ι₂ (s i) with | .inl a => h₁ a | .inr b => h₂ b.1) = h₂ (s i)
               by_cases h : s i = t₂
               · rw [h, hι₂_t₂]; dsimp only; rw [ht₁, ht₂]
               · rw [hι₂_ne (s i) h] },
         ht₁⟩
      left_inv := fun ⟨h, _⟩ ↦ by
        ext x
        cases x with
        | inl a =>
          change (h.comp ι₁) a = h (.inl a)
          rw [RelHom.comp_apply, glueLeftHom_apply]
        | inr b =>
          change (h.comp ι₂) b.1 = h (.inr b)
          rw [RelHom.comp_apply, hι₂_ne b.1 b.2]
      right_inv := fun (⟨h₁, ht₁⟩, ⟨h₂, ht₂⟩) ↦ by
        refine Prod.ext (Subtype.ext (by
          ext a
          change ({ toFun := fun | .inl x => h₁ x | .inr b => h₂ b.1, map_rel' := _ } :
            RelHom (glueAtStruct T₁ t₁ T₂ t₂) D).comp ι₁ a = h₁ a
          rw [RelHom.comp_apply, glueLeftHom_apply]; rfl)) (Subtype.ext (by
          ext a
          change ({ toFun := fun | .inl x => h₁ x | .inr b => h₂ b.1, map_rel' := _ } :
            RelHom (glueAtStruct T₁ t₁ T₂ t₂) D).comp ι₂ a = h₂ a
          rw [RelHom.comp_apply]
          change (match ι₂ a with | .inl x => h₁ x | .inr b => h₂ b.1) = h₂ a
          by_cases ha : a = t₂
          · rw [ha, hι₂_t₂]
            exact ht₁.trans ht₂.symm
          · rw [hι₂_ne a ha])) }

/-- Pointed constraint homomorphism count multiplies when gluing a rooted ftree `(T₂, t₂)` onto
coordinate `s` of a constraint `c₁` of `T₁`. -/
theorem homCountPointedConstraint_glueAtStruct {σ : RelSig.{u}}
    {τ₁ : Type v} {τ₂ : Type w} {δ : Type*}
    (T₁ : RelStruct σ τ₁) (t₁ : τ₁) (c₁ : Constraint T₁) (s : Fin (σ.arity c₁.sym))
    (T₂ : RelStruct σ τ₂) (t₂ : τ₂)
    (D : RelStruct σ δ) (d : δ) (c' : Constraint D) (hR : c₁.sym = c'.sym) :
    homCountPointedConstraint (glueAtStruct T₁ (c₁.tuple s) T₂ t₂) (.inl t₁)
      ((glueLeftHom T₁ (c₁.tuple s) T₂ t₂).mapConstraint c₁) D d c' =
    homCountPointedConstraint T₁ t₁ c₁ D d c' *
      homCountPointed T₂ t₂ D (c'.tuple (Fin.cast (congrArg σ.arity hR) s)) := by
  classical
  simp only [homCountPointedConstraint_eq_card, homCountPointed_eq_card]
  rw [← Nat.card_prod]
  let x₁ := c₁.tuple s
  let ι₁ := glueLeftHom T₁ x₁ T₂ t₂
  let ι₂ := glueRightHom T₁ x₁ T₂ t₂
  have hι₂_t₂ : ι₂ t₂ = .inl x₁ := glueRightHom_apply_self T₁ x₁ T₂ t₂
  have hι₂_ne : ∀ (a : τ₂) (ha : a ≠ t₂), ι₂ a = .inr ⟨a, ha⟩ :=
    fun _ ha ↦ glueRightHom_apply_ne T₁ x₁ T₂ t₂ ha
  have hcast : ∀ (h : RelHom T₁ D), h.mapConstraint c₁ = c' →
      h x₁ = c'.tuple (Fin.cast (congrArg σ.arity hR) s) := by
    intro h hc
    cases c₁ with | mk R₁ tup₁ => cases c' with | mk R₂ tup₂ =>
    dsimp only [Constraint.sym_sigma] at hR
    subst hR
    have heq : h ∘ tup₁.1 = tup₂.1 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hc).2)
    exact congrFun heq s
  apply Nat.card_congr
  refine
    { toFun := fun ⟨h, ht, hc⟩ ↦
        have hc₁ : (h.comp ι₁).mapConstraint c₁ = c' := by
          rw [RelHom.comp_mapConstraint]; exact hc
        (⟨h.comp ι₁, by rw [RelHom.comp_apply, glueLeftHom_apply]; exact ht, hc₁⟩,
         ⟨h.comp ι₂, by
           rw [RelHom.comp_apply, hι₂_t₂]
           have h0 := hcast (h.comp ι₁) hc₁
           rw [RelHom.comp_apply, glueLeftHom_apply] at h0
           exact h0⟩)
      invFun := fun (⟨h₁, ht₁, hc₁⟩, ⟨h₂, ht₂⟩) ↦
        ⟨{ toFun := fun
             | .inl a => h₁ a
             | .inr b => h₂ b.1
           map_rel' := fun R tup htup ↦ by
             unfold glueAtStruct at htup; dsimp only at htup
             rcases Finset.mem_union.1 htup with h1 | h2
             · rcases Finset.mem_image.1 h1 with ⟨u, hu, rfl⟩
               exact h₁.map_rel hu
             · rcases Finset.mem_image.1 h2 with ⟨u, hu, rfl⟩
               convert h₂.map_rel hu using 1
               ext i
               change (match ι₂ (u i) with | .inl a => h₁ a | .inr b => h₂ b.1) = h₂ (u i)
               by_cases h : u i = t₂
               · rw [h, hι₂_t₂]; dsimp only; rw [hcast h₁ hc₁, ht₂]
               · rw [hι₂_ne (u i) h] },
         ht₁, hc₁⟩
      left_inv := fun ⟨h, _, _⟩ ↦ by
        ext x
        cases x with
        | inl a =>
          change (h.comp ι₁) a = h (.inl a)
          rw [RelHom.comp_apply, glueLeftHom_apply]
        | inr b =>
          change (h.comp ι₂) b.1 = h (.inr b)
          rw [RelHom.comp_apply, hι₂_ne b.1 b.2]
      right_inv := fun (⟨h₁, _, hc₁⟩, ⟨h₂, ht₂⟩) ↦ by
        refine Prod.ext (Subtype.ext (by
          ext a
          change ({ toFun := fun | .inl x => h₁ x | .inr b => h₂ b.1, map_rel' := _ } :
            RelHom (glueAtStruct T₁ x₁ T₂ t₂) D).comp ι₁ a = h₁ a
          rw [RelHom.comp_apply, glueLeftHom_apply]; rfl)) (Subtype.ext (by
          ext a
          change ({ toFun := fun | .inl x => h₁ x | .inr b => h₂ b.1, map_rel' := _ } :
            RelHom (glueAtStruct T₁ x₁ T₂ t₂) D).comp ι₂ a = h₂ a
          rw [RelHom.comp_apply]
          change (match ι₂ a with | .inl x => h₁ x | .inr b => h₂ b.1) = h₂ a
          by_cases ha : a = t₂
          · rw [ha, hι₂_t₂]
            exact (hcast h₁ hc₁).trans ht₂.symm
          · rw [hι₂_ne a ha])) }

end Papers.arxiv_2107_02956
