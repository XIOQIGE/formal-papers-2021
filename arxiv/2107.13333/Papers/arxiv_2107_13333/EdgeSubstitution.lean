/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javiera Barrera, Eduardo Moreno, Gonzalo
   Muñoz, Pablo Romero, "Exact reliability optimization for series-parallel graphs using convex
   envelopes", Networks 80:235-248, 2022, DOI: https://doi.org/10.1002/net.22089,
   https://arxiv.org/abs/2107.13333 (version arXiv:2107.13333). Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Reliability
public import Papers.arxiv_2107_13333.SeriesParallelDefs

/-!
# Edge Substitution and Series-Parallel Reduction Isomorphisms

Auxiliary multigraph edge-replacement operations (`substituteEdge`, `substituteProb`) and
graph isomorphisms (`isoSubstituteSingleEdge`, `isoSubstituteBanana`, `isoSubstituteParallel`,
`isoSubstituteSeries`) supporting the Satyanarayana–Wood inductive reliability proof in
`Papers.arxiv_2107_13333.SeriesParallel` (Barrera, Moreno, Muñoz, and Romero, *Networks*
80:235–248, 2022, `arXiv:2107.13333`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped Graph unitInterval

namespace Papers.arxiv_2107_13333

section EdgeSubstitution

/-- Vertex equivalence relation identifying `s₀ ~ B.src` and `t₀ ~ B.snk` when replacing edge `e₀`
between `s₀` and `t₀` by a two-terminal multigraph `B`. -/
def subSetoid {α α' β' : Type*} (s₀ t₀ : α) (B : Graph.TwoTerminal α' β') :
    Setoid (α ⊕ α') :=
  Setoid.mk (Relation.EqvGen fun x y ↦
    (x = Sum.inl s₀ ∧ y = Sum.inr B.src) ∨ (x = Sum.inl t₀ ∧ y = Sum.inr B.snk))
    (Relation.EqvGen.is_equivalence _)

lemma sub_eqv_inl {α α' β' : Type*} (s₀ t₀ : α) (B : Graph.TwoTerminal α' β') :
    Quotient.mk (subSetoid s₀ t₀ B) (Sum.inl s₀) =
      Quotient.mk (subSetoid s₀ t₀ B) (Sum.inr B.src) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩))

lemma sub_eqv_inr {α α' β' : Type*} (s₀ t₀ : α) (B : Graph.TwoTerminal α' β') :
    Quotient.mk (subSetoid s₀ t₀ B) (Sum.inl t₀) =
      Quotient.mk (subSetoid s₀ t₀ B) (Sum.inr B.snk) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))

/-- Canonical representative on `α ⊕ α'` collapsing `Sum.inr B.src` to `Sum.inl s₀` and
`Sum.inr B.snk` to `Sum.inl t₀`. -/
def subNorm {α α' β' : Type*} [DecidableEq α'] (s₀ t₀ : α) (B : Graph.TwoTerminal α' β') :
    α ⊕ α' → α ⊕ α'
  | Sum.inl x => Sum.inl x
  | Sum.inr y => if y = B.src then Sum.inl s₀ else if y = B.snk then Sum.inl t₀ else Sum.inr y

lemma subNorm_respects {α α' β' : Type*} [DecidableEq α'] (s₀ t₀ : α)
    (B : Graph.TwoTerminal α' β') (hB : B.src ≠ B.snk) :
    ∀ a b, (subSetoid s₀ t₀ B) a b → subNorm s₀ t₀ B a = subNorm s₀ t₀ B b := by
  intro a b hab; change Relation.EqvGen _ a b at hab
  induction hab with
  | rel _ _ hxy => rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [subNorm, hB.symm]
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

lemma subMk_eq_iff {α α' β' : Type*} [DecidableEq α'] {s₀ t₀ : α}
    {B : Graph.TwoTerminal α' β'} (hB : B.src ≠ B.snk) (z₁ z₂ : α ⊕ α') :
    Quotient.mk (subSetoid s₀ t₀ B) z₁ = Quotient.mk (subSetoid s₀ t₀ B) z₂ ↔
      subNorm s₀ t₀ B z₁ = subNorm s₀ t₀ B z₂ := by
  refine ⟨fun h ↦ congrArg (Quotient.lift (subNorm s₀ t₀ B) (subNorm_respects s₀ t₀ B hB)) h,
    fun h ↦ ?_⟩
  have hq : ∀ z : α ⊕ α', Quotient.mk (subSetoid s₀ t₀ B) z =
      Quotient.mk (subSetoid s₀ t₀ B) (subNorm s₀ t₀ B z) := by
    rintro (x | y); · rfl
    · dsimp only [subNorm]; split_ifs with h1 h2
      · subst h1; exact (sub_eqv_inl s₀ t₀ B).symm
      · subst h2; exact (sub_eqv_inr s₀ t₀ B).symm
      · rfl
  rw [hq z₁, hq z₂, h]

lemma sym2_eq_or_eq_of_eq {γ : Type*} {a b c d : γ} (h : s(a, b) = s(c, d)) :
    a = c ∨ a = d := by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]

/-- Replace a single non-loop edge `e₀` between `s₀` and `t₀` in `H₀` by the two-terminal
multigraph `B`, identifying `s₀ ~ B.src` and `t₀ ~ B.snk`. -/
def substituteEdge {α β α' β' : Type*} (H₀ : Graph α β) (e₀ : β) (s₀ t₀ : α)
    (B : Graph.TwoTerminal α' β') : Graph (Quotient (subSetoid s₀ t₀ B)) (β ⊕ β') where
  vertexSet := {q | ∃ x : α ⊕ α', Quotient.mk (subSetoid s₀ t₀ B) x = q ∧
    Sum.elim (· ∈ V(H₀)) (· ∈ V(B.graph)) x}
  edgeSet := {e | Sum.elim (fun f ↦ f ∈ E(H₀) ∧ f ≠ e₀) (fun g ↦ g ∈ E(B.graph)) e}
  IsLink e q₁ q₂ := match e with
    | Sum.inl f => f ≠ e₀ ∧ ∃ x y : α, H₀.IsLink f x y ∧
        s(Quotient.mk (subSetoid s₀ t₀ B) (Sum.inl x),
          Quotient.mk (subSetoid s₀ t₀ B) (Sum.inl y)) = s(q₁, q₂)
    | Sum.inr g => ∃ x y : α', B.graph.IsLink g x y ∧
        s(Quotient.mk (subSetoid s₀ t₀ B) (Sum.inr x),
          Quotient.mk (subSetoid s₀ t₀ B) (Sum.inr y)) = s(q₁, q₂)
  isLink_symm e _ := match e with
    | Sum.inl _ => { symm _ _ := fun ⟨hne, x, y, hl, hs⟩ ↦ ⟨hne, x, y, hl, hs.trans Sym2.eq_swap⟩ }
    | Sum.inr _ => { symm _ _ := fun ⟨x, y, hl, hs⟩ ↦ ⟨x, y, hl, hs.trans Sym2.eq_swap⟩ }
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h h' := match e with
    | Sum.inl _ => by
      rcases h with ⟨_, x, y, hl, hs⟩; rcases h' with ⟨_, x', y', hl', hs'⟩
      rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sym2_eq_or_eq_of_eq (hs.symm.trans hs')
      · exact sym2_eq_or_eq_of_eq (hs.symm.trans ((Sym2.eq_swap (a := _) (b := _)).trans hs'))
    | Sum.inr _ => by
      rcases h with ⟨x, y, hl, hs⟩; rcases h' with ⟨x', y', hl', hs'⟩
      rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sym2_eq_or_eq_of_eq (hs.symm.trans hs')
      · exact sym2_eq_or_eq_of_eq (hs.symm.trans ((Sym2.eq_swap (a := _) (b := _)).trans hs'))
  edge_mem_iff_exists_isLink e := match e with
    | Sum.inl _ => ⟨fun ⟨hf, hne⟩ ↦ let ⟨x, y, hl⟩ := H₀.exists_isLink_of_mem_edgeSet hf
        ⟨_, _, hne, x, y, hl, rfl⟩, fun ⟨_, _, hne, _, _, hl, _⟩ ↦ ⟨hl.edge_mem, hne⟩⟩
    | Sum.inr _ => ⟨fun hg ↦ let ⟨x, y, hl⟩ := B.graph.exists_isLink_of_mem_edgeSet hg
        ⟨_, _, x, y, hl, rfl⟩, fun ⟨_, _, _, _, hl, _⟩ ↦ hl.edge_mem⟩

/-- Equivalence decomposing `E(substituteEdge H₀ e₀ s₀ t₀ B)` into surviving edges of `H₀` and
edges of `B`. -/
def subEdgeEquiv {α β α' β' : Type*}
    (H₀ : Graph α β) (e₀ : β) (s₀ t₀ : α) (B : Graph.TwoTerminal α' β') :
    ({f : E(H₀) // f.1 ≠ e₀} ⊕ E(B.graph)) ≃ E(substituteEdge H₀ e₀ s₀ t₀ B) where
  toFun := fun x ↦ match x with
    | Sum.inl ⟨f, hf⟩ => ⟨Sum.inl f.1, ⟨f.2, hf⟩⟩ | Sum.inr g => ⟨Sum.inr g.1, g.2⟩
  invFun := fun ⟨e, he⟩ ↦ match e, he with
    | Sum.inl f, hf => Sum.inl ⟨⟨f, hf.1⟩, hf.2⟩ | Sum.inr g, hg => Sum.inr ⟨g, hg⟩
  left_inv := fun x ↦ by rcases x with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;> rfl
  right_inv := fun ⟨e, _⟩ ↦ by rcases e with _ | _ <;> rfl

/-- Edge reliability assignment on `substituteEdge H₀ e₀ s₀ t₀ B` combining `p₀` on `H₀` and
`pB` on `B`. -/
noncomputable def substituteProb {α β α' β' : Type*}
    (H₀ : Graph α β) (e₀ : β) (s₀ t₀ : α) (B : Graph.TwoTerminal α' β')
    (p₀ : E(H₀) → ℝ) (pB : E(B.graph) → ℝ) : E(substituteEdge H₀ e₀ s₀ t₀ B) → ℝ
  | ⟨Sum.inl f, hf⟩ => p₀ ⟨f, hf.1⟩
  | ⟨Sum.inr g, hg⟩ => pB ⟨g, hg⟩

@[simp] theorem substituteProb_inl {α β α' β' : Type*}
    (H₀ : Graph α β) (e₀ : β) (s₀ t₀ : α) (B : Graph.TwoTerminal α' β')
    (p₀ : E(H₀) → ℝ) (pB : E(B.graph) → ℝ) {f : β}
    (hf : (Sum.inl f : β ⊕ β') ∈ E(substituteEdge H₀ e₀ s₀ t₀ B)) :
    substituteProb H₀ e₀ s₀ t₀ B p₀ pB ⟨Sum.inl f, hf⟩ = p₀ ⟨f, hf.1⟩ := rfl

@[simp] theorem substituteProb_inr {α β α' β' : Type*}
    (H₀ : Graph α β) (e₀ : β) (s₀ t₀ : α) (B : Graph.TwoTerminal α' β')
    (p₀ : E(H₀) → ℝ) (pB : E(B.graph) → ℝ) {g : β'}
    (hg : (Sum.inr g : β ⊕ β') ∈ E(substituteEdge H₀ e₀ s₀ t₀ B)) :
    substituteProb H₀ e₀ s₀ t₀ B p₀ pB ⟨Sum.inr g, hg⟩ = pB ⟨g, hg⟩ := rfl

/-- Substituting a single-edge block for `e₀` yields a multigraph isomorphic to `H₀`. -/
noncomputable def isoSubstituteSingleEdge {α β : Type*} (H₀ : Graph α β) {e₀ : β}
    {s₀ t₀ : α} (he₀ : e₀ ∈ E(H₀)) (hlink₀ : H₀.IsLink e₀ s₀ t₀) :
    H₀.Iso (substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.singleEdge (0 : Fin 2) 1 ())) := by
  have decB : DecidableEq β := Classical.decEq β
  let B0 := Graph.TwoTerminal.singleEdge (0 : Fin 2) 1 ()
  let mk := Quotient.mk (subSetoid s₀ t₀ B0)
  have h0 : mk (Sum.inr 0) = mk (Sum.inl s₀) := (sub_eqv_inl s₀ t₀ B0).symm
  have h1 : mk (Sum.inr 1) = mk (Sum.inl t₀) := (sub_eqv_inr s₀ t₀ B0).symm
  have hne01 : B0.src ≠ B0.snk := by
    simp only [B0, Graph.TwoTerminal.singleEdge_src, Graph.TwoTerminal.singleEdge_snk]; decide
  refine
    { vertexEquiv :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨mk (Sum.inl x), ⟨Sum.inl x, rfl, hx⟩⟩
          invFun := fun ⟨q, hq⟩ ↦
            ⟨match Quotient.lift (subNorm s₀ t₀ B0)
                (subNorm_respects s₀ t₀ B0 hne01) q with
              | Sum.inl x => x | Sum.inr _ => s₀, by
              rcases hq with ⟨x | a, rfl, hx⟩; · exact hx
              · change (match subNorm s₀ t₀ B0 (Sum.inr a) with
                  | Sum.inl x => x | Sum.inr _ => s₀) ∈ V(H₀)
                fin_cases a <;> simp [B0, subNorm, hlink₀.left_mem, hlink₀.right_mem]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨q, hq⟩ ↦ by
            ext; rcases hq with ⟨x | a, rfl, _⟩
            · rfl
            · fin_cases a
              · exact h0.symm
              · exact h1.symm }
      edgeEquiv :=
        { toFun := fun ⟨f, hf⟩ ↦
            if hfe : f = e₀ then ⟨Sum.inr (), by simp [substituteEdge]⟩
            else ⟨Sum.inl f, ⟨hf, hfe⟩⟩
          invFun := fun ⟨e, he⟩ ↦ match e, he with
            | Sum.inl f, hf => ⟨f, hf.1⟩ | Sum.inr (), _ => ⟨e₀, he₀⟩
          left_inv := fun ⟨f, hf⟩ ↦ by
            by_cases hfe : f = e₀
            · subst hfe
              have h1 : (if h : f = f then
                  (⟨Sum.inr (), by simp [B0, substituteEdge]⟩ :
                    E(substituteEdge H₀ f s₀ t₀ B0))
                  else ⟨Sum.inl f, ⟨hf, h⟩⟩) =
                  ⟨Sum.inr (), by simp [B0, substituteEdge]⟩ := dite_eq_left rfl
              dsimp only [Equiv.coe_fn_mk]
              rw [h1]
            · have h1 : (if h : f = e₀ then
                  (⟨Sum.inr (), by simp [B0, substituteEdge]⟩ :
                    E(substituteEdge H₀ e₀ s₀ t₀ B0))
                  else ⟨Sum.inl f, ⟨hf, h⟩⟩) =
                  ⟨Sum.inl f, ⟨hf, hfe⟩⟩ := dite_eq_right hfe
              dsimp only [Equiv.coe_fn_mk]
              rw [h1]
          right_inv := fun ⟨e, he⟩ ↦ by
            rcases e with f | u
            · exact Subtype.ext (by simp [show f ≠ e₀ from he.2])
            · cases u; simp }
      map_isLink_iff := fun ⟨f, hf⟩ ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        by_cases hfe : f = e₀
        · subst hfe
          dsimp only [Equiv.coe_fn_mk]
          simp only [↓reduceDIte, substituteEdge, B0,
            Graph.TwoTerminal.singleEdge_graph, Graph.banana_isLink, Set.mem_singleton_iff]
          rw [hlink₀.isLink_iff_sym2_eq]
          refine ⟨?_, fun hxy ↦ ⟨0, 1, by simp, by
            dsimp only [B0, mk] at h0 h1 ⊢
            rw [h0, h1]
            rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap⟩⟩
          rintro ⟨a, b, ⟨_, hab⟩, hs⟩
          rcases Sym2.eq_iff.mp hs with ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ <;>
            (have hx' := (subMk_eq_iff hne01 _ _).mp hxa
             have hy' := (subMk_eq_iff hne01 _ _).mp hyb
             rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
               (simp only [B0, subNorm, Graph.TwoTerminal.singleEdge_src,
                  Graph.TwoTerminal.singleEdge_snk, ↓reduceIte, one_ne_zero,
                  Sum.inl.injEq] at hx' hy'
                subst hx' hy'; first | rfl | exact Sym2.eq_swap))
        · dsimp only [Equiv.coe_fn_mk]
          simp only [hfe, ↓reduceDIte, substituteEdge, ne_eq, not_false_eq_true, true_and]
          refine ⟨?_, fun hl ↦ ⟨x, y, hl, rfl⟩⟩
          rintro ⟨x', y', hl, hs⟩
          rcases Sym2.eq_iff.mp hs with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ <;>
            (have hx'' := (subMk_eq_iff hne01 _ _).mp hx'
             have hy'' := (subMk_eq_iff hne01 _ _).mp hy'
             dsimp only [subNorm] at hx'' hy''
             simp only [Sum.inl.injEq] at hx'' hy''
             subst hx'' hy''; first | exact hl | exact hl.symm) }

theorem isoSubstituteSingleEdge_edgeEquiv_apply_eq {α β : Type*} (H₀ : Graph α β) {e₀ : β}
    {s₀ t₀ : α} (he₀ : e₀ ∈ E(H₀)) (hlink₀ : H₀.IsLink e₀ s₀ t₀) :
    (isoSubstituteSingleEdge H₀ he₀ hlink₀).edgeEquiv ⟨e₀, he₀⟩ =
      ⟨Sum.inr (), by simp [substituteEdge]⟩ := by
  dsimp only [isoSubstituteSingleEdge]
  simp

theorem isoSubstituteSingleEdge_edgeEquiv_apply_ne {α β : Type*} (H₀ : Graph α β) {e₀ : β}
    {s₀ t₀ : α} (he₀ : e₀ ∈ E(H₀)) (hlink₀ : H₀.IsLink e₀ s₀ t₀) {f : β} (hf : f ∈ E(H₀))
    (hfe : f ≠ e₀) :
    (isoSubstituteSingleEdge H₀ he₀ hlink₀).edgeEquiv ⟨f, hf⟩ =
      ⟨Sum.inl f, ⟨hf, hfe⟩⟩ := by
  dsimp only [isoSubstituteSingleEdge]
  simp [hfe]

/-- Substituting a two-terminal multigraph `B` (`B.src ≠ B.snk`) for the unique edge of a
single-edge banana multigraph yields a multigraph isomorphic to `B.graph`. -/
noncomputable def isoSubstituteBanana {α' β' : Type*} {B : Graph.TwoTerminal α' β'}
    (hB : B.src ≠ B.snk) :
    B.graph.Iso
      (substituteEdge (Graph.banana B.src B.snk ({()} : Set Unit)) () B.src B.snk B) := by
  have decA : DecidableEq α' := Classical.decEq α'
  let H₀ := Graph.banana B.src B.snk ({()} : Set Unit)
  let mk := Quotient.mk (subSetoid B.src B.snk B)
  have hs : mk (Sum.inl B.src) = mk (Sum.inr B.src) := sub_eqv_inl B.src B.snk B
  have ht : mk (Sum.inl B.snk) = mk (Sum.inr B.snk) := sub_eqv_inr B.src B.snk B
  refine
    { vertexEquiv :=
        { toFun := fun ⟨y, hy⟩ ↦ ⟨mk (Sum.inr y), ⟨Sum.inr y, rfl, hy⟩⟩
          invFun := fun ⟨q, hq⟩ ↦
            ⟨match Quotient.lift (@subNorm _ _ _ decA B.src B.snk B)
                (@subNorm_respects _ _ _ decA B.src B.snk B hB) q with
              | Sum.inl x => x | Sum.inr y => y, by
              rcases hq with ⟨x | y, rfl, hx⟩
              · rcases (by simpa [H₀] using hx : x = B.src ∨ x = B.snk) with rfl | rfl <;>
                  simp [subNorm, B.src_mem, B.snk_mem]
              · dsimp only [mk, Quotient.lift_mk, subNorm]
                split_ifs with h1 h2 <;> simp_all [B.src_mem, B.snk_mem]⟩
          left_inv := fun ⟨y, _⟩ ↦ by
            ext; dsimp only [mk, Quotient.lift_mk, subNorm]; split_ifs with h1 h2 <;> simp_all
          right_inv := fun ⟨q, hq⟩ ↦ by
            ext; rcases hq with ⟨x | y, rfl, hx⟩
            · rcases (by simpa [H₀] using hx : x = B.src ∨ x = B.snk) with rfl | rfl
              · dsimp only [mk, Quotient.lift_mk, subNorm]; exact hs.symm
              · dsimp only [mk, Quotient.lift_mk, subNorm]; exact ht.symm
            · dsimp only [mk, Quotient.lift_mk, subNorm]
              split_ifs with h1 h2 <;> simp_all }
      edgeEquiv :=
        { toFun := fun ⟨g, hg⟩ ↦ ⟨Sum.inr g, hg⟩
          invFun := fun ⟨e, he⟩ ↦ match e, he with
            | Sum.inl _, hf => absurd rfl hf.2 | Sum.inr g, hg => ⟨g, hg⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨e, he⟩ ↦ by
            rcases e with f | g
            · exact absurd rfl he.2
            · simp }
      map_isLink_iff := fun ⟨g, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
        simp only [substituteEdge]; refine ⟨?_, fun hl ↦ ⟨x, y, hl, rfl⟩⟩
        rintro ⟨x', y', hl, hsym⟩
        dsimp only at hl
        rcases Sym2.eq_iff.mp hsym with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ <;>
          (have hx'' := (@subMk_eq_iff _ _ _ decA _ _ _ hB _ _).mp hx'
           have hy'' := (@subMk_eq_iff _ _ _ decA _ _ _ hB _ _).mp hy'
           dsimp only [subNorm] at hx'' hy''
           split_ifs at hx'' hy'' <;>
             simp_all only [Sum.inl.injEq, Sum.inr.injEq, hB.symm] <;>
             exact hl.symm) }

lemma mem_edgeSet_of_some_mem_insert {β : Type*} {E : Set β} {f : β}
    (hf : (some f : Option β) ∈ insert none (some '' E)) : f ∈ E := by
  rcases Set.mem_insert_iff.mp hf with h | ⟨g, hg, hgf⟩
  · cases h
  · cases hgf; exact hg

/-- Edge equivalence between `Unit ⊕ E` and `insert none (some '' E)`. -/
def optEdgeEquiv {β : Type*} (E : Set β) :
    (Unit ⊕ E) ≃ {e : Option β | e ∈ insert none (some '' E)} where
  toFun := Sum.elim (fun _ ↦ ⟨none, Set.mem_insert none _⟩)
    (fun f ↦ ⟨some f.1, Set.mem_insert_of_mem none ⟨f.1, f.2, rfl⟩⟩)
  invFun := fun ⟨e, he⟩ ↦ match e, he with
    | none, _ => Sum.inl () | some f, hf => Sum.inr ⟨f, mem_edgeSet_of_some_mem_insert hf⟩
  left_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨_, _⟩ <;> rfl
  right_inv := fun ⟨e, _⟩ ↦ by rcases e with _ | _ <;> rfl

/-- Auxiliary graph duplicating edge `e₀` (between `s₀` and `t₀`) into `some e₀` and `none`. -/
abbrev parDupGraph {α β : Type*} (H₀ : Graph α β) {s₀ t₀ : α}
    (hs₀ : s₀ ∈ V(H₀)) (ht₀ : t₀ ∈ V(H₀)) : Graph α (Option β) where
  vertexSet := V(H₀)
  edgeSet := insert none (some '' E(H₀))
  IsLink e x y := match e with | none => s(x, y) = s(s₀, t₀) | some f => H₀.IsLink f x y
  isLink_symm e _ := match e with
    | none => { symm _ _ := fun hs ↦ by dsimp only; exact Sym2.eq_swap.trans hs }
    | some _ => { symm _ _ := fun hl ↦ hl.symm }
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ := match e with
    | none => fun h h' ↦ sym2_eq_or_eq_of_eq (h.trans h'.symm)
    | some f => fun h h' ↦ by
      rcases h.eq_and_eq_or_eq_and_eq h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := match e with
    | none => ⟨fun _ ↦ ⟨s₀, t₀, rfl⟩, fun _ ↦ Set.mem_insert none _⟩
    | some f =>
      ⟨fun hf ↦ by
        obtain ⟨x, y, hl⟩ := H₀.exists_isLink_of_mem_edgeSet (mem_edgeSet_of_some_mem_insert hf)
        exact ⟨x, y, hl⟩,
      fun ⟨_, _, hl⟩ ↦ Set.mem_insert_of_mem none ⟨f, hl.edge_mem, rfl⟩⟩
  left_mem_of_isLink {e _ _} h := match e with
    | none => by rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    | some _ => h.left_mem

@[simp] theorem parDupGraph_isLink_some {α β : Type*} (H₀ : Graph α β) {s₀ t₀ : α}
    (hs₀ : s₀ ∈ V(H₀)) (ht₀ : t₀ ∈ V(H₀)) (f : β) (x y : α) :
    (parDupGraph H₀ hs₀ ht₀).IsLink (some f) x y ↔ H₀.IsLink f x y := Iff.rfl

/-- Edge equivalence between `Unit ⊕ E(H₀)` and `E(parDupGraph H₀ hs₀ ht₀)`. -/
def parDupEdgeEquiv {α β : Type*} (H₀ : Graph α β) {s₀ t₀ : α}
    (hs₀ : s₀ ∈ V(H₀)) (ht₀ : t₀ ∈ V(H₀)) :
    (Unit ⊕ E(H₀)) ≃ E(parDupGraph H₀ hs₀ ht₀) :=
  (optEdgeEquiv E(H₀)).trans
    { toFun := fun ⟨e, he⟩ ↦ ⟨e, he⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨e, he⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

lemma mem_edgeSet_of_some_mem_parDupGraph {α β : Type*} {H₀ : Graph α β} {s₀ t₀ : α}
    {hs₀ : s₀ ∈ V(H₀)} {ht₀ : t₀ ∈ V(H₀)} {f : β}
    (hf : some f ∈ (parDupGraph H₀ hs₀ ht₀).edgeSet) : f ∈ H₀.edgeSet :=
  mem_edgeSet_of_some_mem_insert hf

lemma allTerminalReliability_parDupGraph {α β : Type*} [DecidableEq β]
    (H₀ : Graph α β) [Fintype E(H₀)] {e₀ : β} (he₀ : e₀ ∈ E(H₀)) {s₀ t₀ : α}
    (hlink₀ : H₀.IsLink e₀ s₀ t₀) (p₀ : E(H₀) → ℝ)
    [instPar : Fintype E(parDupGraph H₀ hlink₀.left_mem hlink₀.right_mem)] (y₁ y₂ : ℝ) :
    (parDupGraph H₀ hlink₀.left_mem hlink₀.right_mem).allTerminalReliability
      (fun e ↦ match e.1, e.2 with
        | none, _ => y₂
        | some f, hf =>
          if f = e₀ then y₁ else p₀ ⟨f, mem_edgeSet_of_some_mem_parDupGraph hf⟩) =
      H₀.allTerminalReliability
        (fun f ↦ if f.1 = e₀ then Graph.parallelReductionProb y₁ y₂ else p₀ f) := by
  let G := parDupGraph H₀ hlink₀.left_mem hlink₀.right_mem
  have h1 : (some e₀ : Option β) ∈ E(G) := Set.mem_insert_of_mem none ⟨e₀, he₀, rfl⟩
  have h2 : (none : Option β) ∈ E(G) := Set.mem_insert none _
  let φ : H₀.Iso (G.deleteEdges ({(none : Option β)} : Set (Option β))) :=
    { vertexEquiv := Equiv.refl _
      edgeEquiv :=
        { toFun := fun ⟨f, hf⟩ ↦ ⟨some f, ⟨Set.mem_insert_of_mem none ⟨f, hf, rfl⟩, by simp⟩⟩
          invFun := fun ⟨e, he⟩ ↦ ⟨match e with | some f => f | none => e₀, by
            rcases Set.mem_insert_iff.mp he.1 with h | ⟨g, hg, hgf⟩
            · exact absurd h he.2
            · cases hgf; exact hg⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨e, he⟩ ↦ by
            rcases e with _ | f
            · exact absurd (Set.mem_singleton none) he.2
            · rfl }
      map_isLink_iff := fun ⟨f, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
        simp only [G, parDupGraph, Graph.deleteEdges_isLink, Set.mem_singleton_iff,
          reduceCtorEq, not_false_eq_true, and_true]
        exact Iff.rfl }
  let instDel : Fintype E(G.deleteEdges ({(none : Option β)} : Set (Option β))) :=
    Fintype.ofEquiv _ φ.edgeEquiv
  let instG : Fintype E(parDupGraph H₀ hlink₀.left_mem hlink₀.right_mem) :=
    Fintype.ofEquiv (Unit ⊕ E(H₀)) (parDupEdgeEquiv H₀ hlink₀.left_mem hlink₀.right_mem)
  obtain rfl : instPar = instG := Subsingleton.elim _ _
  let pG : E(G) → ℝ := fun e ↦ match e.1, e.2 with
    | none, _ => y₂
    | some f, hf => if f = e₀ then y₁ else p₀ ⟨f, mem_edgeSet_of_some_mem_parDupGraph hf⟩
  have h1' : (some e₀ : Option β) ∈ E(parDupGraph H₀ hlink₀.left_mem hlink₀.right_mem) := h1
  have h2' : (none : Option β) ∈ E(parDupGraph H₀ hlink₀.left_mem hlink₀.right_mem) := h2
  rw [@Graph.allTerminalReliability_deleteEdges_singleton_parallel _ _ _ instG _ _
    h1' h2' (by simp) _ _ (by simpa [G, parDupGraph] using hlink₀) rfl instDel _]
  rw [← @Graph.Iso.allTerminalReliability_eq _ _ _ _ H₀ _ _ instDel φ]
  congr 1; ext ⟨f, hf⟩
  dsimp only [φ, pG, Equiv.coe_fn_mk]
  by_cases hfe : f = e₀ <;> simp [hfe]

/-- Auxiliary graph subdividing edge `e₀` (between `s₀` and `t₀`) via new degree-2 vertex `none`. -/
abbrev serSubGraph {α β : Type*} [DecidableEq β] (H₀ : Graph α β) (e₀ : β)
    (he₀ : e₀ ∈ E(H₀)) {s₀ t₀ : α} (hs₀ : s₀ ∈ V(H₀)) (ht₀ : t₀ ∈ V(H₀)) :
    Graph (Option α) (Option β) where
  vertexSet := insert none (some '' V(H₀))
  edgeSet := insert none (some '' E(H₀))
  IsLink e x y := match e with
    | none => s(x, y) = s(none, some t₀)
    | some f => if f = e₀ then s(x, y) = s(none, some s₀)
        else ∃ u v : α, H₀.IsLink f u v ∧ s(x, y) = s(some u, some v)
  isLink_symm e _ :=
    { symm := fun x y h ↦ by
        cases e with
        | none => exact Sym2.eq_swap.trans h
        | some f =>
          dsimp only at h ⊢
          split_ifs at h ⊢
          · exact Sym2.eq_swap.trans h
          · rcases h with ⟨u, v, hl, hs⟩; exact ⟨u, v, hl, Sym2.eq_swap.trans hs⟩ }
  eq_or_eq_of_isLink_of_isLink e x y x' y' h h' := by
    cases e with
    | none => exact sym2_eq_or_eq_of_eq (h.trans h'.symm)
    | some f =>
      dsimp only at h h'
      split_ifs at h h'
      · exact sym2_eq_or_eq_of_eq (h.trans h'.symm)
      · rcases h with ⟨u, v, hl, hs⟩; rcases h' with ⟨u', v', hl', hs'⟩
        rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact sym2_eq_or_eq_of_eq (hs.trans hs'.symm)
        · exact sym2_eq_or_eq_of_eq
            (hs.trans ((Sym2.eq_swap (a := some u) (b := some v)).trans hs'.symm))
  edge_mem_iff_exists_isLink e := by
    cases e with
    | none => exact ⟨fun _ ↦ ⟨none, some t₀, rfl⟩, fun _ ↦ Set.mem_insert none _⟩
    | some f =>
      refine ⟨fun hf ↦ ?_, fun ⟨_, _, h⟩ ↦ ?_⟩
      · have hg := mem_edgeSet_of_some_mem_insert hf
        by_cases hfe : f = e₀
        · exact ⟨none, some s₀, by simp [hfe]⟩
        · obtain ⟨u, v, hl⟩ := H₀.exists_isLink_of_mem_edgeSet hg
          refine ⟨some u, some v, ?_⟩
          dsimp only; simp only [hfe, ↓reduceIte]; exact ⟨u, v, hl, rfl⟩
      · dsimp only at h; split_ifs at h with hfe
        · subst hfe; exact Set.mem_insert_of_mem none ⟨f, he₀, rfl⟩
        · rcases h with ⟨_, _, hl, _⟩; exact Set.mem_insert_of_mem none ⟨f, hl.edge_mem, rfl⟩
  left_mem_of_isLink {e x y} h := by
    cases e with
    | none =>
      rcases Sym2.eq_iff.mp h with ⟨hx, _⟩ | ⟨hx, _⟩
      · exact hx.symm ▸ Set.mem_insert none _
      · exact hx.symm ▸ Set.mem_insert_of_mem none ⟨t₀, ht₀, rfl⟩
    | some f =>
      dsimp only at h; split_ifs at h
      · rcases Sym2.eq_iff.mp h with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact hx.symm ▸ Set.mem_insert none _
        · exact hx.symm ▸ Set.mem_insert_of_mem none ⟨s₀, hs₀, rfl⟩
      · rcases h with ⟨u, v, hl, hs⟩
        rcases Sym2.eq_iff.mp hs with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact hx.symm ▸ Set.mem_insert_of_mem none ⟨u, hl.left_mem, rfl⟩
        · exact hx.symm ▸ Set.mem_insert_of_mem none ⟨v, hl.right_mem, rfl⟩

theorem serSubGraph_isLink_some_self {α β : Type*} [DecidableEq β] (H₀ : Graph α β)
    (e₀ : β) (he₀ : e₀ ∈ E(H₀)) {s₀ t₀ : α} (hs₀ : s₀ ∈ V(H₀)) (ht₀ : t₀ ∈ V(H₀)) :
    (serSubGraph H₀ e₀ he₀ hs₀ ht₀).IsLink (some e₀) (some s₀) none := by
  simp [Sym2.eq_swap]

/-- Edge equivalence between `Unit ⊕ E(H₀)` and `E(serSubGraph H₀ e₀ he₀ hs₀ ht₀)`. -/
def serSubEdgeEquiv {α β : Type*} [DecidableEq β] (H₀ : Graph α β) (e₀ : β)
    (he₀ : e₀ ∈ E(H₀)) {s₀ t₀ : α} (hs₀ : s₀ ∈ V(H₀)) (ht₀ : t₀ ∈ V(H₀)) :
    (Unit ⊕ E(H₀)) ≃ E(serSubGraph H₀ e₀ he₀ hs₀ ht₀) :=
  (optEdgeEquiv E(H₀)).trans
    { toFun := fun ⟨e, he⟩ ↦ ⟨e, he⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨e, he⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

lemma mem_edgeSet_of_some_mem_serSubGraph {α β : Type*} [DecidableEq β] {H₀ : Graph α β}
    {e₀ : β} {he₀ : e₀ ∈ E(H₀)} {s₀ t₀ : α} {hs₀ : s₀ ∈ V(H₀)} {ht₀ : t₀ ∈ V(H₀)} {f : β}
    (hf : some f ∈ (serSubGraph H₀ e₀ he₀ hs₀ ht₀).edgeSet) : f ∈ H₀.edgeSet :=
  mem_edgeSet_of_some_mem_insert hf

private def mapSomeEdgeGraph {α γ : Type*} (G : Graph α γ) : Graph α (Option γ) where
  vertexSet := V(G)
  edgeSet := some '' E(G)
  IsLink e x y := match e with | none => False | some f => G.IsLink f x y
  isLink_symm e _ := match e with
    | none => { symm _ _ := False.elim }
    | some _ => { symm _ _ := fun hl ↦ hl.symm }
  eq_or_eq_of_isLink_of_isLink e x y x' y' := match e with
    | none => fun h _ ↦ False.elim h
    | some _ => fun h h' ↦ G.eq_or_eq_of_isLink_of_isLink h h'
  edge_mem_iff_exists_isLink e := by
    cases e with
    | none => exact ⟨(by rintro ⟨_, _, h⟩; cases h), fun ⟨_, _, h⟩ ↦ False.elim h⟩
    | some f =>
      exact ⟨fun hf ↦ by
         rcases hf with ⟨g, hg, hgf⟩; cases hgf
         obtain ⟨u, v, hl⟩ := G.exists_isLink_of_mem_edgeSet hg
         exact ⟨u, v, hl⟩,
       fun ⟨_, _, hl⟩ ↦ ⟨f, hl.edge_mem, rfl⟩⟩
  left_mem_of_isLink {e _ _} h := match e with
    | none => False.elim h
    | some _ => h.left_mem

private noncomputable def isoMapSomeEdgeGraph {α γ : Type*} (G : Graph α γ) :
    G.Iso (mapSomeEdgeGraph G) where
  vertexEquiv := Equiv.refl _
  edgeEquiv :=
    { toFun := fun ⟨f, hf⟩ ↦ ⟨some f, ⟨f, hf, rfl⟩⟩
      invFun := fun ⟨e, he⟩ ↦
        have hne : Nonempty γ := by rcases he with ⟨f, _, _⟩; exact ⟨f⟩
        ⟨e.getD (Classical.choice hne), by rcases he with ⟨f, hf, rfl⟩; exact hf⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, he⟩ ↦ by rcases he with ⟨_, _, rfl⟩; rfl }
  map_isLink_iff := fun _ _ _ ↦ Iff.rfl

lemma allTerminalReliability_serSubGraph {α β : Type*} [DecidableEq β]
    (H₀ : Graph α β) [Fintype E(H₀)] {e₀ : β} (he₀ : e₀ ∈ E(H₀)) {s₀ t₀ : α}
    (hlink₀ : H₀.IsLink e₀ s₀ t₀) (p₀ : E(H₀) → ℝ)
    [instSer : Fintype E(serSubGraph H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem)] {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    (serSubGraph H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem).allTerminalReliability
      (fun e ↦ match e.1, e.2 with
        | none, _ => y₂
        | some f, hf =>
          if f = e₀ then y₁ else p₀ ⟨f, mem_edgeSet_of_some_mem_serSubGraph hf⟩) =
      Graph.parallelReductionProb y₁ y₂ *
        H₀.allTerminalReliability
          (fun f ↦ if f.1 = e₀ then Graph.seriesReductionProb y₁ y₂ else p₀ f) := by
  let G := serSubGraph H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem
  let instG := Fintype.ofEquiv _ (serSubEdgeEquiv H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem)
  let Glift := mapSomeEdgeGraph G
  let φLift := isoMapSomeEdgeGraph G
  let instGlift : Fintype E(Glift) := Fintype.ofEquiv _ φLift.edgeEquiv
  let G' : Graph (Option α) (Option (Option β)) :=
    { vertexSet := some '' V(H₀)
      edgeSet := insert none ((some ∘ some) '' (E(H₀) \ {e₀}))
      IsLink e x y := match e with
        | none => s(x, y) = s(some s₀, some t₀)
        | some none => False
        | some (some f) => f ≠ e₀ ∧ ∃ u v : α, H₀.IsLink f u v ∧ s(x, y) = s(some u, some v)
      isLink_symm e _ :=
        { symm := fun x y h ↦ by
            cases e with
            | none => exact Sym2.eq_swap.trans h
            | some o =>
              cases o with
              | none => exact False.elim h
              | some f => rcases h with ⟨hfe, u, v, hl, hs⟩
                          exact ⟨hfe, u, v, hl, Sym2.eq_swap.trans hs⟩ }
      eq_or_eq_of_isLink_of_isLink e x y x' y' h h' := by
        cases e with
        | none => exact sym2_eq_or_eq_of_eq (h.trans h'.symm)
        | some o =>
          cases o with
          | none => exact False.elim h
          | some f =>
            rcases h with ⟨_, u, v, hl, hs⟩; rcases h' with ⟨_, u', v', hl', hs'⟩
            rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact sym2_eq_or_eq_of_eq (hs.trans hs'.symm)
            · exact sym2_eq_or_eq_of_eq
                (hs.trans ((Sym2.eq_swap (a := some u) (b := some v)).trans hs'.symm))
      edge_mem_iff_exists_isLink e := by
        cases e with
        | none => exact ⟨fun _ ↦ ⟨some s₀, some t₀, rfl⟩, fun _ ↦ Set.mem_insert none _⟩
        | some o =>
          cases o with
          | none =>
            exact ⟨(fun h ↦ by
                rcases Set.mem_insert_iff.mp h with h1 | ⟨_, _, hgf⟩
                · cases h1
                · cases hgf),
              fun ⟨_, _, h⟩ ↦ False.elim h⟩
          | some f =>
            refine ⟨fun hf ↦ ?_,
              fun ⟨_, _, hfe, u, v, hl, _⟩ ↦
                Set.mem_insert_of_mem none ⟨f, ⟨hl.edge_mem, hfe⟩, rfl⟩⟩
            rcases Set.mem_insert_iff.mp hf with h | ⟨g, hg, hgf⟩
            · cases h
            · cases hgf
              obtain ⟨u, v, hl⟩ := H₀.exists_isLink_of_mem_edgeSet hg.1
              exact ⟨some u, some v, hg.2, u, v, hl, rfl⟩
      left_mem_of_isLink {e x y} h := by
        cases e with
        | none =>
          rcases Sym2.eq_iff.mp h with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact ⟨s₀, hlink₀.left_mem, hx.symm⟩
          · exact ⟨t₀, hlink₀.right_mem, hx.symm⟩
        | some o =>
          cases o with
          | none => exact False.elim h
          | some f =>
            rcases h with ⟨_, u, v, hl, hs⟩
            rcases Sym2.eq_iff.mp hs with ⟨hx, _⟩ | ⟨hx, _⟩
            · exact ⟨u, hl.left_mem, hx.symm⟩
            · exact ⟨v, hl.right_mem, hx.symm⟩ }
  let φ' : H₀.Iso G' :=
    { vertexEquiv :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨some x, ⟨x, hx, rfl⟩⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x.getD s₀, by rcases hx with ⟨a, ha, rfl⟩; exact ha⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, hx⟩ ↦ by rcases hx with ⟨a, _, rfl⟩; rfl }
      edgeEquiv :=
        { toFun := fun ⟨f, hf⟩ ↦
            if hfe : f = e₀ then ⟨none, Set.mem_insert none _⟩
            else ⟨some (some f), Set.mem_insert_of_mem none ⟨f, ⟨hf, hfe⟩, rfl⟩⟩
          invFun := fun ⟨e, he⟩ ↦ match e, he with
            | none, _ => ⟨e₀, he₀⟩
            | some none, he => absurd (by
                rcases Set.mem_insert_iff.mp he with h | ⟨_, _, h⟩ <;> cases h) id
            | some (some f), hf => ⟨f, by
                rcases Set.mem_insert_iff.mp hf with h | ⟨g, hg, hgf⟩
                · cases h
                · cases hgf; exact hg.1⟩
          left_inv := fun ⟨f, hf⟩ ↦ by
            by_cases hfe : f = e₀
            · subst hfe
              have h1 : (if h : f = f then (⟨none, Set.mem_insert none _⟩ : E(G'))
                  else ⟨some (some f), Set.mem_insert_of_mem none ⟨f, ⟨hf, h⟩, rfl⟩⟩) =
                  ⟨none, Set.mem_insert none _⟩ := dite_eq_left rfl
              dsimp only [Equiv.coe_fn_mk]
              rw [h1]
            · have h1 : (if h : f = e₀ then (⟨none, Set.mem_insert none _⟩ : E(G'))
                  else ⟨some (some f), Set.mem_insert_of_mem none ⟨f, ⟨hf, h⟩, rfl⟩⟩) =
                  ⟨some (some f), Set.mem_insert_of_mem none ⟨f, ⟨hf, hfe⟩, rfl⟩⟩ :=
                dite_eq_right hfe
              dsimp only [Equiv.coe_fn_mk]
              rw [h1]
          right_inv := fun ⟨e, he⟩ ↦ by
            rcases e with _ | (_ | f)
            · simp
            · rcases Set.mem_insert_iff.mp he with h | h
              · cases h
              · rcases h with ⟨_, _, h⟩; cases h
            · have hfe : f ≠ e₀ := by
                rcases Set.mem_insert_iff.mp he with h | h
                · cases h
                · rcases h with ⟨g, hg, hgf⟩; cases hgf; exact hg.2
              simp [hfe] }
      map_isLink_iff := fun ⟨f, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
        dsimp only [Equiv.coe_fn_mk]
        by_cases hfe : f = e₀
        · subst hfe; simp only [↓reduceDIte, G']
          rw [hlink₀.isLink_iff_sym2_eq]
          refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
          · rcases Sym2.eq_iff.mp hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · cases hx; cases hy; rfl
            · cases hx; cases hy; exact Sym2.eq_swap
          · rcases Sym2.eq_iff.mp hs with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
              (cases hx; cases hy; first | rfl | exact Sym2.eq_swap)
        · simp only [hfe, ↓reduceDIte, G']
          refine ⟨?_, fun hl ↦ ⟨hfe, x, y, hl, rfl⟩⟩
          rintro ⟨_, u, v, hl, hs⟩; rcases Sym2.eq_iff.mp hs with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ <;>
            (cases hx'; cases hy'; first | exact hl | exact hl.symm) }
  let instG' : Fintype E(G') := Fintype.ofEquiv _ φ'.edgeEquiv
  have h1 : (some (some e₀) : Option (Option β)) ∈ E(Glift) :=
    ⟨some e₀, Set.mem_insert_of_mem none ⟨e₀, he₀, rfl⟩, rfl⟩
  have h2 : (some none : Option (Option β)) ∈ E(Glift) :=
    ⟨none, Set.mem_insert none _, rfl⟩
  have hdeg : ∀ e ∈ E(Glift), Glift.Inc e none → e = some (some e₀) ∨ e = some none := by
    rintro (_ | (_ | f)) he ⟨z, hl⟩
    · exact False.elim hl
    · exact Or.inr rfl
    · simp only [Glift, mapSomeEdgeGraph, G] at hl; split_ifs at hl with hfe
      · exact Or.inl (congrArg (some ∘ some) hfe)
      · rcases hl with ⟨_, _, _, hs⟩; rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hV' : V(G') = V(Glift) \ {none} := by
    ext x; rcases x with _ | a <;> simp [G', Glift, mapSomeEdgeGraph, G]
  have hE' : E(G') = insert none (E(Glift) \ {some (some e₀), some none}) := by
    ext e; rcases e with _ | (_ | f)
    · simp [G', Glift, mapSomeEdgeGraph, G]
    · simp [G', Glift, mapSomeEdgeGraph, G]
    · simp only [G', Glift, mapSomeEdgeGraph, G, Function.comp_apply,
        Set.mem_insert_iff, reduceCtorEq, Set.mem_image, Option.some.injEq, exists_eq_right,
        Set.mem_sdiff, Set.mem_singleton_iff, false_or]
      by_cases hfe : f = e₀ <;> simp [hfe, he₀]
  have hlink' : ∀ e x y, G'.IsLink e x y ↔
      (e = none ∧ s(x, y) = s(some s₀, some t₀)) ∨
      (e ∈ E(Glift) \ {some (some e₀), some none} ∧ Glift.IsLink e x y) := by
    intro e x y; rcases e with _ | (_ | f)
    · simp [G', Glift, mapSomeEdgeGraph, G]
    · simp [G', Glift, mapSomeEdgeGraph, G]
    · simp only [G', Glift, mapSomeEdgeGraph, G, reduceCtorEq, false_and, false_or,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, not_or]
      by_cases hfe : f = e₀
      · subst hfe; simp
      · simp only [hfe, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        exact ⟨fun ⟨u, v, hl, hs⟩ ↦
            ⟨⟨Set.mem_image_of_mem some
                (Set.mem_insert_of_mem none (Set.mem_image_of_mem some hl.edge_mem)),
              by simp⟩, ⟨u, v, hl, hs⟩⟩,
          fun ⟨_, u, v, hl, hs⟩ ↦ ⟨u, v, hl, hs⟩⟩
  let pG : E(G) → ℝ := fun e ↦ match e.1, e.2 with
    | none, _ => y₂
    | some f, hf => if f = e₀ then y₁ else p₀ ⟨f, mem_edgeSet_of_some_mem_serSubGraph hf⟩
  let pGlift : E(Glift) → ℝ := fun e ↦ pG (φLift.edgeEquiv.symm e)
  let instGSer : Fintype E(serSubGraph H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem) :=
    Fintype.ofEquiv (Unit ⊕ E(H₀)) (serSubEdgeEquiv H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem)
  obtain rfl : instSer = instGSer := Subsingleton.elim _ _
  let φLift' : (serSubGraph H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem).Iso Glift := φLift
  have hpG : (fun e : E(serSubGraph H₀ e₀ he₀ hlink₀.left_mem hlink₀.right_mem) ↦
      match e.1, e.2 with
      | none, _ => y₂
      | some f, hf => if f = e₀ then y₁ else p₀ ⟨f, mem_edgeSet_of_some_mem_serSubGraph hf⟩) =
      fun e ↦ pGlift (φLift'.edgeEquiv e) :=
    funext fun ⟨e, hf⟩ ↦ by
      rcases e with _ | f <;>
        (dsimp only [pGlift, φLift']; rw [Equiv.symm_apply_apply])
  rw [hpG, @Graph.Iso.allTerminalReliability_eq _ _ _ _ _ Glift instGSer instGlift φLift' pGlift]
  have hy₁' : pGlift ⟨some (some e₀), h1⟩ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [pGlift, pG, φLift, isoMapSomeEdgeGraph] using hy₁
  have hy₂' : pGlift ⟨some none, h2⟩ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [pGlift, pG, φLift, isoMapSomeEdgeGraph] using hy₂
  rw [@Graph.allTerminalReliability_series_reduction _ _ Glift G' instGlift instG' _ _ _ _ _ _
    h1 h2 (by simp)
    (by simp [Glift, mapSomeEdgeGraph]) (by simp) (by simp)
    (by simp [Glift, mapSomeEdgeGraph, G])
    (by simp [Glift, mapSomeEdgeGraph, G])
    hdeg hV' hE' hlink' pGlift hy₁' hy₂']
  congr 1
  · simp [pGlift, pG, φLift, isoMapSomeEdgeGraph]
  · rw [← @Graph.Iso.allTerminalReliability_eq _ _ _ _ H₀ G' _ instG' φ']
    congr 1; ext ⟨f, hf⟩
    dsimp only [φ', Equiv.coe_fn_mk]
    by_cases hfe : f = e₀
    · simp [hfe, pGlift, pG, φLift, isoMapSomeEdgeGraph]
    · simp [hfe, pGlift, pG, φLift, isoMapSomeEdgeGraph]

/-- Edge equivalence decomposing a two-block edge substitution into two single-edge steps. -/
def subStepEdgeEquiv {β β₁ β₂ : Type*} (E₀ : Set β) (e₀ : β) (E₁ : Set β₁) (E₂ : Set β₂) :
    {e : β ⊕ (β₁ ⊕ β₂) // Sum.elim (fun f ↦ f ∈ E₀ ∧ f ≠ e₀) (Sum.elim (· ∈ E₁) (· ∈ E₂)) e} ≃
    {e : (Option β ⊕ β₁) ⊕ β₂ //
      Sum.elim (fun e' ↦ Sum.elim (fun o ↦ o ∈ insert none (some '' E₀) ∧ o ≠ some e₀)
        (· ∈ E₁) e' ∧ e' ≠ Sum.inl none) (· ∈ E₂) e} where
  toFun := fun ⟨e, he⟩ ↦ match e, he with
    | Sum.inl f, hf => ⟨Sum.inl (Sum.inl (some f)),
        ⟨⟨Set.mem_insert_of_mem none ⟨f, hf.1, rfl⟩, by simp [hf.2]⟩, by simp⟩⟩
    | Sum.inr (Sum.inl g₁), hg₁ => ⟨Sum.inl (Sum.inr g₁), ⟨hg₁, by simp⟩⟩
    | Sum.inr (Sum.inr g₂), hg₂ => ⟨Sum.inr g₂, hg₂⟩
  invFun := fun ⟨e, he⟩ ↦ match e, he with
    | Sum.inl (Sum.inl (some f)), hf => ⟨Sum.inl f,
        ⟨mem_edgeSet_of_some_mem_insert hf.1.1, fun hfe ↦ hf.1.2 (congrArg some hfe)⟩⟩
    | Sum.inl (Sum.inl none), hf => absurd rfl hf.2
    | Sum.inl (Sum.inr g₁), hg₁ => ⟨Sum.inr (Sum.inl g₁), hg₁.1⟩
    | Sum.inr g₂, hg₂ => ⟨Sum.inr (Sum.inr g₂), hg₂⟩
  left_inv := fun ⟨e, _⟩ ↦ by rcases e with f | (g₁ | g₂) <;> rfl
  right_inv := fun ⟨e, he⟩ ↦ by
    rcases e with ((_ | f) | g₁) | g₂
    · exact absurd rfl he.2
    · rfl
    · rfl
    · rfl

lemma sub_isLink_iff_of_vEquiv {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (vEquiv : V(G₁) ≃ V(G₂))
    {p₁ q₁ : V(G₁)} {p₂ q₂ : V(G₂)}
    (hp : vEquiv p₁ = p₂) (hq : vEquiv q₁ = q₂) (x y : V(G₁)) :
    s(p₂.1, q₂.1) = s((vEquiv x).1, (vEquiv y).1) ↔ s(p₁.1, q₁.1) = s(x.1, y.1) := by
  subst hp hq
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp' : p₁ = x := vEquiv.injective (Subtype.ext h1)
      have hq' : q₁ = y := vEquiv.injective (Subtype.ext h2)
      rw [hp', hq']
    · have hp' : p₁ = y := vEquiv.injective (Subtype.ext h1)
      have hq' : q₁ = x := vEquiv.injective (Subtype.ext h2)
      rw [hp', hq']; exact Sym2.eq_swap
  · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp' : p₁ = x := Subtype.ext h1
      have hq' : q₁ = y := Subtype.ext h2
      rw [hp', hq']
    · have hp' : p₁ = y := Subtype.ext h1
      have hq' : q₁ = x := Subtype.ext h2
      rw [hp', hq']; exact Sym2.eq_swap

/-- Vertex bijection for factoring `B₁ +_P B₂` edge substitution into two sequential steps. -/
def isoSubstituteParallelVertexEquiv {α β α₁ β₁ α₂ β₂ : Type*}
    (H₀ : Graph α β) (e₀ : β) {s₀ t₀ : α} (hs₀ : s₀ ∈ V(H₀)) (ht₀ : t₀ ∈ V(H₀))
    (B₁ : Graph.TwoTerminal α₁ β₁) (B₂ : Graph.TwoTerminal α₂ β₂) :
    V(substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂)) ≃
      V(substituteEdge
        (substituteEdge (parDupGraph H₀ hs₀ ht₀) (some e₀) s₀ t₀ B₁)
        (Sum.inl none)
        (Quotient.mk (subSetoid s₀ t₀ B₁) (Sum.inl s₀))
        (Quotient.mk (subSetoid s₀ t₀ B₁) (Sum.inl t₀))
        B₂) := by
  let s₁ := Quotient.mk (subSetoid s₀ t₀ B₁) (Sum.inl s₀)
  let t₁ := Quotient.mk (subSetoid s₀ t₀ B₁) (Sum.inl t₀)
  let mkL := Quotient.mk (subSetoid s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂))
  let mk₁ := Quotient.mk (subSetoid s₀ t₀ B₁)
  let mk₂ := Quotient.mk (subSetoid s₁ t₁ B₂)
  have h_s0_B1 : mk₂ (Sum.inl (mk₁ (Sum.inl s₀))) = mk₂ (Sum.inl (mk₁ (Sum.inr B₁.src))) :=
    congrArg (fun q ↦ mk₂ (Sum.inl q)) (sub_eqv_inl s₀ t₀ B₁)
  have h_t0_B1 : mk₂ (Sum.inl (mk₁ (Sum.inl t₀))) = mk₂ (Sum.inl (mk₁ (Sum.inr B₁.snk))) :=
    congrArg (fun q ↦ mk₂ (Sum.inl q)) (sub_eqv_inr s₀ t₀ B₁)
  have h_s0_B2 : mk₂ (Sum.inl (mk₁ (Sum.inl s₀))) = mk₂ (Sum.inr B₂.src) :=
    sub_eqv_inl s₁ t₁ B₂
  have h_t0_B2 : mk₂ (Sum.inl (mk₁ (Sum.inl t₀))) = mk₂ (Sum.inr B₂.snk) :=
    sub_eqv_inr s₁ t₁ B₂
  let toR_par : α₁ ⊕ α₂ → Quotient (subSetoid s₁ t₁ B₂)
    | Sum.inl y₁ => mk₂ (Sum.inl (mk₁ (Sum.inr y₁))) | Sum.inr y₂ => mk₂ (Sum.inr y₂)
  have htoR_par : ∀ a b, (Graph.TwoTerminal.parallelSetoid B₁ B₂) a b → toR_par a = toR_par b := by
    intro a b hab; change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ hxy => rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                     · exact h_s0_B1.symm.trans h_s0_B2
                     · exact h_t0_B1.symm.trans h_t0_B2
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  let toR_sum : α ⊕ Quotient (Graph.TwoTerminal.parallelSetoid B₁ B₂) →
      Quotient (subSetoid s₁ t₁ B₂)
    | Sum.inl x => mk₂ (Sum.inl (mk₁ (Sum.inl x))) | Sum.inr q => Quotient.lift toR_par htoR_par q
  have htoR_sum : ∀ a b, (subSetoid s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂)) a b →
      toR_sum a = toR_sum b := by
    intro a b hab; change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ hxy => rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h_s0_B1; exact h_t0_B1]
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  let toL_1 : α ⊕ α₁ → Quotient (subSetoid s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂))
    | Sum.inl x => mkL (Sum.inl x) | Sum.inr y₁ => mkL (Sum.inr (Quotient.mk _ (Sum.inl y₁)))
  have htoL_1 : ∀ a b, (subSetoid s₀ t₀ B₁) a b → toL_1 a = toL_1 b := by
    intro a b hab; change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ hxy => rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                       [exact sub_eqv_inl s₀ t₀ _; exact sub_eqv_inr s₀ t₀ _]
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  let toL_2 : Quotient (subSetoid s₀ t₀ B₁) ⊕ α₂ →
      Quotient (subSetoid s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂))
    | Sum.inl q₁ => Quotient.lift toL_1 htoL_1 q₁
    | Sum.inr y₂ => mkL (Sum.inr (Quotient.mk _ (Sum.inr y₂)))
  have htoL_2 : ∀ a b, (subSetoid s₁ t₁ B₂) a b → toL_2 a = toL_2 b := by
    intro a b hab; change Relation.EqvGen _ a b at hab
    have hsrc : (B₁.parallelComp B₂).src = ⟦Sum.inr B₂.src⟧ :=
      @Quotient.sound _ (Graph.TwoTerminal.parallelSetoid B₁ B₂)
        (Sum.inl B₁.src) (Sum.inr B₂.src)
        (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩))
    have hsnk : (B₁.parallelComp B₂).snk = ⟦Sum.inr B₂.snk⟧ :=
      @Quotient.sound _ (Graph.TwoTerminal.parallelSetoid B₁ B₂)
        (Sum.inl B₁.snk) (Sum.inr B₂.snk)
        (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
    induction hab with
    | rel _ _ hxy =>
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (sub_eqv_inl s₀ t₀ _).trans (congrArg (fun q ↦ mkL (Sum.inr q)) hsrc)
      · exact (sub_eqv_inr s₀ t₀ _).trans (congrArg (fun q ↦ mkL (Sum.inr q)) hsnk)
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  exact
    { toFun := fun ⟨q, hq⟩ ↦ ⟨Quotient.lift toR_sum htoR_sum q, by
        rcases hq with ⟨x | q', rfl, hx⟩
        · exact ⟨Sum.inl (mk₁ (Sum.inl x)), rfl,
            ⟨Sum.inl x, @And.intro _
              (Sum.elim (fun z ↦ z ∈ (parDupGraph H₀ hs₀ ht₀).vertexSet)
                (fun z ↦ z ∈ B₁.graph.vertexSet) (Sum.inl x)) rfl hx⟩⟩
        · rcases hx with ⟨y₁ | y₂, rfl, hy⟩
          · exact ⟨Sum.inl (mk₁ (Sum.inr y₁)), rfl, ⟨Sum.inr y₁, rfl, hy⟩⟩
          · exact ⟨Sum.inr y₂, rfl, hy⟩⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨Quotient.lift toL_2 htoL_2 q, by
        rcases hq with ⟨q₁ | y₂, rfl, hq₁⟩
        · rcases hq₁ with ⟨x | y₁, rfl, hx⟩
          · exact ⟨Sum.inl x, @And.intro _
              (Sum.elim (fun z ↦ z ∈ H₀.vertexSet)
                (fun z ↦ z ∈ (B₁.parallelComp B₂).graph.vertexSet) (Sum.inl x)) rfl hx⟩
          · exact ⟨Sum.inr (Quotient.mk _ (Sum.inl y₁)), rfl, ⟨Sum.inl y₁, rfl, hx⟩⟩
        · exact ⟨Sum.inr (Quotient.mk _ (Sum.inr y₂)), rfl, ⟨Sum.inr y₂, rfl, hq₁⟩⟩⟩
      left_inv := fun ⟨q, _⟩ ↦ by
        ext; induction q using Quotient.ind with
        | _ z => rcases z with x | q'; · rfl
                 · induction q' using Quotient.ind with | _ y => rcases y with y₁ | y₂ <;> rfl
      right_inv := fun ⟨q, _⟩ ↦ by
        ext; induction q using Quotient.ind with
        | _ z => rcases z with q₁ | y₂
                 · induction q₁ using Quotient.ind with | _ w => rcases w with x | y₁ <;> rfl
                 · rfl }

theorem isoSubstituteParallel_map_isLink_iff {α β α₁ β₁ α₂ β₂ : Type*}
    (H₀ : Graph α β) (e₀ : β) {s₀ t₀ : α} (hs₀ : s₀ ∈ V(H₀)) (ht₀ : t₀ ∈ V(H₀))
    (B₁ : Graph.TwoTerminal α₁ β₁) (B₂ : Graph.TwoTerminal α₂ β₂)
    (e : E(substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂)))
    (x y : V(substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂))) :
    (substituteEdge
        (substituteEdge (parDupGraph H₀ hs₀ ht₀) (some e₀) s₀ t₀ B₁)
        (Sum.inl none)
        (Quotient.mk (subSetoid s₀ t₀ B₁) (Sum.inl s₀))
        (Quotient.mk (subSetoid s₀ t₀ B₁) (Sum.inl t₀))
        B₂).IsLink
      (subStepEdgeEquiv E(H₀) e₀ E(B₁.graph) E(B₂.graph) e).1
      (isoSubstituteParallelVertexEquiv H₀ e₀ hs₀ ht₀ B₁ B₂ x).1
      (isoSubstituteParallelVertexEquiv H₀ e₀ hs₀ ht₀ B₁ B₂ y).1 ↔
    (substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂)).IsLink e.1 x.1 y.1 := by
  let Hpar := parDupGraph H₀ hs₀ ht₀
  let G₁ := substituteEdge Hpar (some e₀) s₀ t₀ B₁
  let s₁ := Quotient.mk (subSetoid s₀ t₀ B₁) (Sum.inl s₀)
  let t₁ := Quotient.mk (subSetoid s₀ t₀ B₁) (Sum.inl t₀)
  let mkL := Quotient.mk (subSetoid s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂))
  let mk₁ := Quotient.mk (subSetoid s₀ t₀ B₁)
  let vEquiv := isoSubstituteParallelVertexEquiv H₀ e₀ hs₀ ht₀ B₁ B₂
  rcases e with ⟨e, he⟩; rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  rcases e with f | (g₁ | g₂)
  · change (substituteEdge G₁ (Sum.inl none) s₁ t₁ B₂).IsLink
        (Sum.inl (Sum.inl (some f))) (vEquiv ⟨x, hx⟩).1 (vEquiv ⟨y, hy⟩).1 ↔
      (substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂)).IsLink
        (Sum.inl f) x y
    constructor
    · rintro ⟨_, a, b, ⟨_, x', y', hl, hopt⟩, hs⟩
      rcases Sym2.eq_iff.mp hopt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he.2, x', y',
          @And.intro _ (s(mkL (Sum.inl x'), mkL (Sum.inl y')) = s(x, y)) hl
            ((sub_isLink_iff_of_vEquiv vEquiv
              (p₁ := ⟨mkL (Sum.inl x'), ⟨Sum.inl x', rfl, hl.left_mem⟩⟩)
              (q₁ := ⟨mkL (Sum.inl y'), ⟨Sum.inl y', rfl, hl.right_mem⟩⟩)
              rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mp hs)⟩
      · exact ⟨he.2, x', y',
          @And.intro _ (s(mkL (Sum.inl x'), mkL (Sum.inl y')) = s(x, y)) hl
            ((sub_isLink_iff_of_vEquiv vEquiv
              (p₁ := ⟨mkL (Sum.inl x'), ⟨Sum.inl x', rfl, hl.left_mem⟩⟩)
              (q₁ := ⟨mkL (Sum.inl y'), ⟨Sum.inl y', rfl, hl.right_mem⟩⟩)
              rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mp
              (Sym2.eq_swap.trans hs))⟩
    · rintro ⟨_, x', y', hl, hs⟩
      exact ⟨by simp, mk₁ (Sum.inl x'), mk₁ (Sum.inl y'),
        ⟨by simp [he.2], x', y',
          @And.intro _ (s(mk₁ (Sum.inl x'), mk₁ (Sum.inl y')) =
            s(mk₁ (Sum.inl x'), mk₁ (Sum.inl y'))) hl rfl⟩,
        (sub_isLink_iff_of_vEquiv vEquiv
          (p₁ := ⟨mkL (Sum.inl x'), ⟨Sum.inl x', rfl, hl.left_mem⟩⟩)
          (q₁ := ⟨mkL (Sum.inl y'), ⟨Sum.inl y', rfl, hl.right_mem⟩⟩)
          rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mpr hs⟩
  · change (substituteEdge G₁ (Sum.inl none) s₁ t₁ B₂).IsLink
        (Sum.inl (Sum.inr g₁)) (vEquiv ⟨x, hx⟩).1 (vEquiv ⟨y, hy⟩).1 ↔
      (substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂)).IsLink
        (Sum.inr (Sum.inl g₁)) x y
    constructor
    · rintro ⟨_, a, b, ⟨x', y', hl, hopt⟩, hs⟩
      rcases Sym2.eq_iff.mp hopt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, _, ⟨x', y', hl, rfl⟩, (sub_isLink_iff_of_vEquiv vEquiv
          (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl x'))),
            ⟨_, rfl, ⟨Sum.inl x', rfl, hl.left_mem⟩⟩⟩)
          (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl y'))),
            ⟨_, rfl, ⟨Sum.inl y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mp hs⟩
      · exact ⟨_, _, ⟨x', y', hl, rfl⟩, (sub_isLink_iff_of_vEquiv vEquiv
          (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl x'))),
            ⟨_, rfl, ⟨Sum.inl x', rfl, hl.left_mem⟩⟩⟩)
          (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl y'))),
            ⟨_, rfl, ⟨Sum.inl y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mp
          (Sym2.eq_swap.trans hs)⟩
    · rintro ⟨q₁, q₂, ⟨x', y', hl, hq⟩, hs⟩
      rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp, mk₁ (Sum.inr x'), mk₁ (Sum.inr y'), ⟨x', y', hl, rfl⟩,
          (sub_isLink_iff_of_vEquiv vEquiv
            (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl x'))),
              ⟨_, rfl, ⟨Sum.inl x', rfl, hl.left_mem⟩⟩⟩)
            (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl y'))),
              ⟨_, rfl, ⟨Sum.inl y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mpr hs⟩
      · exact ⟨by simp, mk₁ (Sum.inr x'), mk₁ (Sum.inr y'), ⟨x', y', hl, rfl⟩,
          (sub_isLink_iff_of_vEquiv vEquiv
            (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl x'))),
              ⟨_, rfl, ⟨Sum.inl x', rfl, hl.left_mem⟩⟩⟩)
            (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl y'))),
              ⟨_, rfl, ⟨Sum.inl y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mpr
            (Sym2.eq_swap.trans hs)⟩
  · change (substituteEdge G₁ (Sum.inl none) s₁ t₁ B₂).IsLink
        (Sum.inr g₂) (vEquiv ⟨x, hx⟩).1 (vEquiv ⟨y, hy⟩).1 ↔
      (substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂)).IsLink
        (Sum.inr (Sum.inr g₂)) x y
    constructor
    · rintro ⟨x', y', hl, hs⟩
      exact ⟨_, _, ⟨x', y', hl, rfl⟩, (sub_isLink_iff_of_vEquiv vEquiv
        (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inr x'))),
          ⟨_, rfl, ⟨Sum.inr x', rfl, hl.left_mem⟩⟩⟩)
        (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inr y'))),
          ⟨_, rfl, ⟨Sum.inr y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mp hs⟩
    · rintro ⟨q₁, q₂, ⟨x', y', hl, hq⟩, hs⟩
      rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x', y', hl, (sub_isLink_iff_of_vEquiv vEquiv
          (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inr x'))),
            ⟨_, rfl, ⟨Sum.inr x', rfl, hl.left_mem⟩⟩⟩)
          (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inr y'))),
            ⟨_, rfl, ⟨Sum.inr y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mpr hs⟩
      · exact ⟨x', y', hl, (sub_isLink_iff_of_vEquiv vEquiv
          (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inr x'))),
            ⟨_, rfl, ⟨Sum.inr x', rfl, hl.left_mem⟩⟩⟩)
          (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inr y'))),
            ⟨_, rfl, ⟨Sum.inr y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mpr
          (Sym2.eq_swap.trans hs)⟩

/-- Isomorphism factoring substitution of `B₁ +_P B₂` into two sequential edge substitutions on
`parDupGraph`. -/
def isoSubstituteParallel {α β α₁ β₁ α₂ β₂ : Type*}
    (H₀ : Graph α β) (e₀ : β) {s₀ t₀ : α} (hs₀ : s₀ ∈ V(H₀)) (ht₀ : t₀ ∈ V(H₀))
    (B₁ : Graph.TwoTerminal α₁ β₁) (B₂ : Graph.TwoTerminal α₂ β₂) :
    (substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.parallelComp B₁ B₂)).Iso
      (substituteEdge
        (substituteEdge (parDupGraph H₀ hs₀ ht₀) (some e₀) s₀ t₀ B₁)
        (Sum.inl none)
        (Quotient.mk (subSetoid s₀ t₀ B₁) (Sum.inl s₀))
        (Quotient.mk (subSetoid s₀ t₀ B₁) (Sum.inl t₀))
        B₂) where
  vertexEquiv := isoSubstituteParallelVertexEquiv H₀ e₀ hs₀ ht₀ B₁ B₂
  edgeEquiv :=
    (Equiv.subtypeEquivRight (fun _ ↦ Iff.rfl)).trans
      ((subStepEdgeEquiv E(H₀) e₀ E(B₁.graph) E(B₂.graph)).trans
        (Equiv.subtypeEquivRight (fun _ ↦ Iff.rfl)))
  map_isLink_iff := isoSubstituteParallel_map_isLink_iff H₀ e₀ hs₀ ht₀ B₁ B₂

/-- Vertex bijection for factoring `B₁ +_S B₂` edge substitution into two sequential steps. -/
def isoSubstituteSeriesVertexEquiv {α β α₁ β₁ α₂ β₂ : Type*} [DecidableEq β]
    (H₀ : Graph α β) (e₀ : β) (he₀ : e₀ ∈ E(H₀)) {s₀ t₀ : α} (hs₀ : s₀ ∈ V(H₀)) (ht₀ : t₀ ∈ V(H₀))
    (B₁ : Graph.TwoTerminal α₁ β₁) (B₂ : Graph.TwoTerminal α₂ β₂) :
    V(substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂)) ≃
      V(substituteEdge
        (substituteEdge (serSubGraph H₀ e₀ he₀ hs₀ ht₀) (some e₀) (some s₀) none B₁)
        (Sum.inl none)
        (Quotient.mk (subSetoid (some s₀) none B₁) (Sum.inl none))
        (Quotient.mk (subSetoid (some s₀) none B₁) (Sum.inl (some t₀)))
        B₂) := by
  let s₁ := Quotient.mk (subSetoid (some s₀) none B₁) (Sum.inl none)
  let t₁ := Quotient.mk (subSetoid (some s₀) none B₁) (Sum.inl (some t₀))
  let mkL := Quotient.mk (subSetoid s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂))
  let mk₁ := Quotient.mk (subSetoid (some s₀) none B₁)
  let mk₂ := Quotient.mk (subSetoid s₁ t₁ B₂)
  have h_s0_B1 : mk₂ (Sum.inl (mk₁ (Sum.inl (some s₀)))) = mk₂ (Sum.inl (mk₁ (Sum.inr B₁.src))) :=
    congrArg (fun q ↦ mk₂ (Sum.inl q)) (sub_eqv_inl (some s₀) none B₁)
  have h_mid_B1 : mk₂ (Sum.inl (mk₁ (Sum.inl none))) = mk₂ (Sum.inl (mk₁ (Sum.inr B₁.snk))) :=
    congrArg (fun q ↦ mk₂ (Sum.inl q)) (sub_eqv_inr (some s₀) none B₁)
  have h_mid_B2 : mk₂ (Sum.inl (mk₁ (Sum.inl none))) = mk₂ (Sum.inr B₂.src) :=
    sub_eqv_inl s₁ t₁ B₂
  have h_t0_B2 : mk₂ (Sum.inl (mk₁ (Sum.inl (some t₀)))) = mk₂ (Sum.inr B₂.snk) :=
    sub_eqv_inr s₁ t₁ B₂
  let toR_ser : α₁ ⊕ α₂ → Quotient (subSetoid s₁ t₁ B₂)
    | Sum.inl y₁ => mk₂ (Sum.inl (mk₁ (Sum.inr y₁))) | Sum.inr y₂ => mk₂ (Sum.inr y₂)
  have htoR_ser : ∀ a b, (Graph.TwoTerminal.seriesSetoid B₁ B₂) a b → toR_ser a = toR_ser b := by
    intro a b hab; change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ hxy => rcases hxy with ⟨rfl, rfl⟩; exact h_mid_B1.symm.trans h_mid_B2
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  let toR_sum : α ⊕ Quotient (Graph.TwoTerminal.seriesSetoid B₁ B₂) →
      Quotient (subSetoid s₁ t₁ B₂)
    | Sum.inl x => mk₂ (Sum.inl (mk₁ (Sum.inl (some x))))
    | Sum.inr q => Quotient.lift toR_ser htoR_ser q
  have htoR_sum : ∀ a b, (subSetoid s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂)) a b →
      toR_sum a = toR_sum b := by
    intro a b hab; change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ hxy => rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h_s0_B1; exact h_t0_B2]
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  let toL_1 : Option α ⊕ α₁ → Quotient (subSetoid s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂))
    | Sum.inl none => mkL (Sum.inr (Quotient.mk _ (Sum.inl B₁.snk)))
    | Sum.inl (some x) => mkL (Sum.inl x)
    | Sum.inr y₁ => mkL (Sum.inr (Quotient.mk _ (Sum.inl y₁)))
  have htoL_1 : ∀ a b, (subSetoid (some s₀) none B₁) a b → toL_1 a = toL_1 b := by
    intro a b hab; change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ hxy => rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact sub_eqv_inl s₀ t₀ _; rfl]
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  let toL_2 : Quotient (subSetoid (some s₀) none B₁) ⊕ α₂ →
      Quotient (subSetoid s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂))
    | Sum.inl q₁ => Quotient.lift toL_1 htoL_1 q₁
    | Sum.inr y₂ => mkL (Sum.inr (Quotient.mk _ (Sum.inr y₂)))
  have htoL_2 : ∀ a b, (subSetoid s₁ t₁ B₂) a b → toL_2 a = toL_2 b := by
    intro a b hab; change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ hxy => rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                     · exact congrArg (fun q ↦ mkL (Sum.inr q))
                         (@Quotient.sound _ (Graph.TwoTerminal.seriesSetoid B₁ B₂)
                           (Sum.inl B₁.snk) (Sum.inr B₂.src)
                           (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩))
                     · exact sub_eqv_inr s₀ t₀ _
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  exact
    { toFun := fun ⟨q, hq⟩ ↦ ⟨Quotient.lift toR_sum htoR_sum q, by
        rcases hq with ⟨x | q', rfl, hx⟩
        · exact ⟨Sum.inl (mk₁ (Sum.inl (some x))), rfl,
            ⟨Sum.inl (some x), rfl, Or.inr ⟨x, hx, rfl⟩⟩⟩
        · rcases hx with ⟨y₁ | y₂, rfl, hy⟩
          · exact ⟨Sum.inl (mk₁ (Sum.inr y₁)), rfl, ⟨Sum.inr y₁, rfl, hy⟩⟩
          · exact ⟨Sum.inr y₂, rfl, hy⟩⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨Quotient.lift toL_2 htoL_2 q, by
        rcases hq with ⟨q₁ | y₂, rfl, hq₁⟩
        · rcases hq₁ with ⟨w | y₁, rfl, hx⟩
          · cases w with
            | none =>
              exact ⟨Sum.inr (Quotient.mk _ (Sum.inl B₁.snk)), rfl,
                ⟨Sum.inl B₁.snk, rfl, B₁.snk_mem⟩⟩
            | some x =>
              rcases Set.mem_insert_iff.mp hx with h | ⟨a, ha, hax⟩
              · cases h
              · cases hax; exact ⟨Sum.inl x, rfl, ha⟩
          · exact ⟨Sum.inr (Quotient.mk _ (Sum.inl y₁)), rfl, ⟨Sum.inl y₁, rfl, hx⟩⟩
        · exact ⟨Sum.inr (Quotient.mk _ (Sum.inr y₂)), rfl, ⟨Sum.inr y₂, rfl, hq₁⟩⟩⟩
      left_inv := fun ⟨q, _⟩ ↦ by
        ext; induction q using Quotient.ind with
        | _ z => rcases z with x | q'; · rfl
                 · induction q' using Quotient.ind with | _ y => rcases y with y₁ | y₂ <;> rfl
      right_inv := fun ⟨q, _⟩ ↦ by
        ext; induction q using Quotient.ind with
        | _ z => rcases z with q₁ | y₂
                 · induction q₁ using Quotient.ind with
                   | _ w => rcases w with z | y₁
                            · cases z with
                              | none => exact h_mid_B1.symm
                              | some x => rfl
                            · rfl
                 · rfl }

theorem isoSubstituteSeries_map_isLink_iff {α β α₁ β₁ α₂ β₂ : Type*} [DecidableEq β]
    (H₀ : Graph α β) (e₀ : β) (he₀ : e₀ ∈ E(H₀)) {s₀ t₀ : α} (hs₀ : s₀ ∈ V(H₀)) (ht₀ : t₀ ∈ V(H₀))
    (B₁ : Graph.TwoTerminal α₁ β₁) (B₂ : Graph.TwoTerminal α₂ β₂)
    (e : E(substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂)))
    (x y : V(substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂))) :
    (substituteEdge
        (substituteEdge (serSubGraph H₀ e₀ he₀ hs₀ ht₀) (some e₀) (some s₀) none B₁)
        (Sum.inl none)
        (Quotient.mk (subSetoid (some s₀) none B₁) (Sum.inl none))
        (Quotient.mk (subSetoid (some s₀) none B₁) (Sum.inl (some t₀)))
        B₂).IsLink
      (subStepEdgeEquiv E(H₀) e₀ E(B₁.graph) E(B₂.graph) e).1
      (isoSubstituteSeriesVertexEquiv H₀ e₀ he₀ hs₀ ht₀ B₁ B₂ x).1
      (isoSubstituteSeriesVertexEquiv H₀ e₀ he₀ hs₀ ht₀ B₁ B₂ y).1 ↔
    (substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂)).IsLink e.1 x.1 y.1 := by
  let Hser := serSubGraph H₀ e₀ he₀ hs₀ ht₀
  let G₁ := substituteEdge Hser (some e₀) (some s₀) none B₁
  let s₁ := Quotient.mk (subSetoid (some s₀) none B₁) (Sum.inl none)
  let t₁ := Quotient.mk (subSetoid (some s₀) none B₁) (Sum.inl (some t₀))
  let mkL := Quotient.mk (subSetoid s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂))
  let mk₁ := Quotient.mk (subSetoid (some s₀) none B₁)
  let vEquiv := isoSubstituteSeriesVertexEquiv H₀ e₀ he₀ hs₀ ht₀ B₁ B₂
  rcases e with ⟨e, he⟩; rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  rcases e with f | (g₁ | g₂)
  · change (substituteEdge G₁ (Sum.inl none) s₁ t₁ B₂).IsLink
        (Sum.inl (Sum.inl (some f))) (vEquiv ⟨x, hx⟩).1 (vEquiv ⟨y, hy⟩).1 ↔
      (substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂)).IsLink
        (Sum.inl f) x y
    constructor
    · rintro ⟨_, a, b, ⟨_, u, v, hlink, hab⟩, hs⟩
      dsimp only [Hser, serSubGraph] at hlink
      simp only [he.2, ↓reduceIte] at hlink
      rcases hlink with ⟨x', y', hl, huv⟩
      rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he.2, x', y', hl, (sub_isLink_iff_of_vEquiv vEquiv
            (p₁ := ⟨mkL (Sum.inl x'), ⟨Sum.inl x', rfl, hl.left_mem⟩⟩)
            (q₁ := ⟨mkL (Sum.inl y'), ⟨Sum.inl y', rfl, hl.right_mem⟩⟩)
            rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mp hs⟩
        · exact ⟨he.2, x', y', hl, (sub_isLink_iff_of_vEquiv vEquiv
            (p₁ := ⟨mkL (Sum.inl x'), ⟨Sum.inl x', rfl, hl.left_mem⟩⟩)
            (q₁ := ⟨mkL (Sum.inl y'), ⟨Sum.inl y', rfl, hl.right_mem⟩⟩)
            rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mp
            (Sym2.eq_swap.trans hs)⟩
      · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he.2, x', y', hl, (sub_isLink_iff_of_vEquiv vEquiv
            (p₁ := ⟨mkL (Sum.inl x'), ⟨Sum.inl x', rfl, hl.left_mem⟩⟩)
            (q₁ := ⟨mkL (Sum.inl y'), ⟨Sum.inl y', rfl, hl.right_mem⟩⟩)
            rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mp
            (Sym2.eq_swap.trans hs)⟩
        · exact ⟨he.2, x', y', hl, (sub_isLink_iff_of_vEquiv vEquiv
            (p₁ := ⟨mkL (Sum.inl x'), ⟨Sum.inl x', rfl, hl.left_mem⟩⟩)
            (q₁ := ⟨mkL (Sum.inl y'), ⟨Sum.inl y', rfl, hl.right_mem⟩⟩)
            rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mp hs⟩
    · rintro ⟨_, x', y', hl, hs⟩
      refine ⟨by simp, mk₁ (Sum.inl (some x')), mk₁ (Sum.inl (some y')),
        ⟨by simp [he.2], some x', some y', ?_, rfl⟩,
        (sub_isLink_iff_of_vEquiv vEquiv
          (p₁ := ⟨mkL (Sum.inl x'), ⟨Sum.inl x', rfl, hl.left_mem⟩⟩)
          (q₁ := ⟨mkL (Sum.inl y'), ⟨Sum.inl y', rfl, hl.right_mem⟩⟩)
          rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mpr hs⟩
      dsimp only [Hser, serSubGraph]
      simp only [he.2, ↓reduceIte]
      exact ⟨x', y', hl, rfl⟩
  · change (substituteEdge G₁ (Sum.inl none) s₁ t₁ B₂).IsLink
        (Sum.inl (Sum.inr g₁)) (vEquiv ⟨x, hx⟩).1 (vEquiv ⟨y, hy⟩).1 ↔
      (substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂)).IsLink
        (Sum.inr (Sum.inl g₁)) x y
    constructor
    · rintro ⟨_, a, b, ⟨x', y', hl, hopt⟩, hs⟩
      rcases Sym2.eq_iff.mp hopt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, _, ⟨x', y', hl, rfl⟩, (sub_isLink_iff_of_vEquiv vEquiv
          (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl x'))),
            ⟨_, rfl, ⟨Sum.inl x', rfl, hl.left_mem⟩⟩⟩)
          (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl y'))),
            ⟨_, rfl, ⟨Sum.inl y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mp hs⟩
      · exact ⟨_, _, ⟨x', y', hl, rfl⟩, (sub_isLink_iff_of_vEquiv vEquiv
          (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl x'))),
            ⟨_, rfl, ⟨Sum.inl x', rfl, hl.left_mem⟩⟩⟩)
          (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl y'))),
            ⟨_, rfl, ⟨Sum.inl y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mp
          (Sym2.eq_swap.trans hs)⟩
    · rintro ⟨q₁, q₂, ⟨x', y', hl, hq⟩, hs⟩
      rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp, mk₁ (Sum.inr x'), mk₁ (Sum.inr y'), ⟨x', y', hl, rfl⟩,
          (sub_isLink_iff_of_vEquiv vEquiv
            (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl x'))),
              ⟨_, rfl, ⟨Sum.inl x', rfl, hl.left_mem⟩⟩⟩)
            (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl y'))),
              ⟨_, rfl, ⟨Sum.inl y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mpr hs⟩
      · exact ⟨by simp, mk₁ (Sum.inr x'), mk₁ (Sum.inr y'), ⟨x', y', hl, rfl⟩,
          (sub_isLink_iff_of_vEquiv vEquiv
            (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl x'))),
              ⟨_, rfl, ⟨Sum.inl x', rfl, hl.left_mem⟩⟩⟩)
            (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inl y'))),
              ⟨_, rfl, ⟨Sum.inl y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mpr
            (Sym2.eq_swap.trans hs)⟩
  · change (substituteEdge G₁ (Sum.inl none) s₁ t₁ B₂).IsLink
        (Sum.inr g₂) (vEquiv ⟨x, hx⟩).1 (vEquiv ⟨y, hy⟩).1 ↔
      (substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂)).IsLink
        (Sum.inr (Sum.inr g₂)) x y
    constructor
    · rintro ⟨x', y', hl, hs⟩
      exact ⟨_, _, ⟨x', y', hl, rfl⟩, (sub_isLink_iff_of_vEquiv vEquiv
        (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inr x'))),
          ⟨_, rfl, ⟨Sum.inr x', rfl, hl.left_mem⟩⟩⟩)
        (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inr y'))),
          ⟨_, rfl, ⟨Sum.inr y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mp hs⟩
    · rintro ⟨q₁, q₂, ⟨x', y', hl, hq⟩, hs⟩
      rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x', y', hl, (sub_isLink_iff_of_vEquiv vEquiv
          (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inr x'))),
            ⟨_, rfl, ⟨Sum.inr x', rfl, hl.left_mem⟩⟩⟩)
          (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inr y'))),
            ⟨_, rfl, ⟨Sum.inr y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mpr hs⟩
      · exact ⟨x', y', hl, (sub_isLink_iff_of_vEquiv vEquiv
          (p₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inr x'))),
            ⟨_, rfl, ⟨Sum.inr x', rfl, hl.left_mem⟩⟩⟩)
          (q₁ := ⟨mkL (Sum.inr (Quotient.mk _ (Sum.inr y'))),
            ⟨_, rfl, ⟨Sum.inr y', rfl, hl.right_mem⟩⟩⟩) rfl rfl ⟨x, hx⟩ ⟨y, hy⟩).mpr
          (Sym2.eq_swap.trans hs)⟩

/-- Isomorphism factoring substitution of `B₁ +_S B₂` into two sequential edge substitutions on
`serSubGraph`. -/
def isoSubstituteSeries {α β α₁ β₁ α₂ β₂ : Type*} [DecidableEq β]
    (H₀ : Graph α β) (e₀ : β) (he₀ : e₀ ∈ E(H₀)) {s₀ t₀ : α} (hs₀ : s₀ ∈ V(H₀)) (ht₀ : t₀ ∈ V(H₀))
    (B₁ : Graph.TwoTerminal α₁ β₁) (B₂ : Graph.TwoTerminal α₂ β₂) :
    (substituteEdge H₀ e₀ s₀ t₀ (Graph.TwoTerminal.seriesComp B₁ B₂)).Iso
      (substituteEdge
        (substituteEdge (serSubGraph H₀ e₀ he₀ hs₀ ht₀) (some e₀) (some s₀) none B₁)
        (Sum.inl none)
        (Quotient.mk (subSetoid (some s₀) none B₁) (Sum.inl none))
        (Quotient.mk (subSetoid (some s₀) none B₁) (Sum.inl (some t₀)))
        B₂) where
  vertexEquiv := isoSubstituteSeriesVertexEquiv H₀ e₀ he₀ hs₀ ht₀ B₁ B₂
  edgeEquiv :=
    (Equiv.subtypeEquivRight (fun _ ↦ Iff.rfl)).trans
      ((subStepEdgeEquiv E(H₀) e₀ E(B₁.graph) E(B₂.graph)).trans
        (Equiv.subtypeEquivRight (fun _ ↦ Iff.rfl)))
  map_isLink_iff := isoSubstituteSeries_map_isLink_iff H₀ e₀ he₀ hs₀ ht₀ B₁ B₂

lemma substituteProb_upd_inl_none {γ β α₁ β₁ : Type*} [DecidableEq β] [DecidableEq β₁]
    (H' : Graph γ (Option β)) (e₀ : β) (s₁ t₁ : γ)
    (B₁ : Graph.TwoTerminal α₁ β₁) (pBase pUpd : E(H') → ℝ)
    (hupd : ∀ e : E(H'), e.1 ≠ none → e.1 ≠ some e₀ → pBase e = pUpd e)
    (pB₁ : E(B₁.graph) → ℝ) (y₂ : ℝ)
    (hpUpd_none : ∀ hnone : (none : Option β) ∈ E(H'), pUpd ⟨none, hnone⟩ = y₂) :
    (fun f : E(substituteEdge H' (some e₀) s₁ t₁ B₁) ↦
      if f.1 = Sum.inl none then y₂
      else substituteProb H' (some e₀) s₁ t₁ B₁ pBase pB₁ f) =
    substituteProb H' (some e₀) s₁ t₁ B₁ pUpd pB₁ := by
  ext ⟨e, he⟩
  cases e with
  | inl o =>
    cases o with
    | none =>
      simp only [substituteProb, ↓reduceIte]
      exact (hpUpd_none (he.1 : (none : Option β) ∈ E(H'))).symm
    | some f =>
      simp only [substituteProb, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
      have hhe : some f ∈ E(H') ∧ some f ≠ some e₀ := he
      exact hupd ⟨some f, hhe.1⟩ (by simp) hhe.2
  | inr g₁ => simp [substituteProb]

end EdgeSubstitution

end Papers.arxiv_2107_13333
