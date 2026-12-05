module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Kim, "Perfect Roman domination in
   middle graphs", arXiv:2106.01539, https://arxiv.org/abs/2106.01539. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01539.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Finset.Card

/-!
# Characterization of Middle Graphs with Equal Roman and Perfect Roman Domination Numbers

This module formalizes the vertex-deletion weight-pushing restriction for middle Roman dominating
functions (`restrictDeleteVertices`), the six structural claims on minimizing perfect middle Roman
dominating functions, the repaired characterization of finite graphs satisfying
$\gamma_R^\star(G) = \gamma_{pR}^\star(G)$
(`middleRomanDomNumber_eq_perfectMiddleRomanDomNumber_iff`), and formal counterexamples showing
why both directions of the literal source statement fail, all under standard Lean axioms.

## Main declarations

- **Vertex-deletion restriction**: `restrictDeleteVertices`,
  `restrictDeleteVertices_isMiddleRomanDom`, `restrictDeleteVertices_weight_add_le`,
  `exists_deleteVertices_mrdf_weight_le`.
- **Structural claims**: `claim1_vertexLevel_two_eq_empty`, `claim2_edgeLevel_one_eq_empty`,
  `claim3_mem_vertexLevel_zero_of_mem_edgeLevel_two`,
  `claim4_mem_edgeLevel_zero_of_adj_edgeLevel_two`, `claim5_adj_mem_vertexLevel_one`,
  `claim6_deleteVertices_edgeLevel_two_eq_bot`.
- **Repaired characterization**: `middleRomanDomNumber_eq_perfectMiddleRomanDomNumber_iff`.
- **Literal-statement counterexamples**: `wheelFourGraph`,
  `literal_thm_forward_counterexample_pathGraph_three`,
  `literal_thm_backward_counterexample_wheelFourGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.01539v1`, Theorem 2.1, lines 168–276):
- Claims 1–6 (`main.tex` L185–269): formalized as `claim1_vertexLevel_two_eq_empty` through
  `claim6_deleteVertices_edgeLevel_two_eq_bot` via the universal weight-pushing restriction
  `restrictDeleteVertices`.
- Theorem 2.1 (`main.tex` L168–173, L274–276): formalized in repaired form as
  `middleRomanDomNumber_eq_perfectMiddleRomanDomNumber_iff`.

## Formalization Notes

In `main.tex` Theorem 2.1 (L168–173), literal
condition (i) ("vertices incident to edges in $E_2$ are adjacent to vertices in $V_1$") omits the
non-$E_2$ edge restriction (i') ("if $uw \in E(G) \setminus E_2$ with $uv \in E_2$, then
$w \in V_1$"), causing both directions of the literal equivalence to fail:
- Forward direction (`→`): refuted by `pathGraph 3`
  (`literal_thm_forward_counterexample_pathGraph_three`), where
  $\gamma_R^\star(P_3) = \gamma_{pR}^\star(P_3) = 3$ while no minimizing MRDF satisfies literal
  (i) and (ii).
- Backward direction (`←`): refuted by the wheel graph $W_4$ (`wheelFourGraph`,
  `literal_thm_backward_counterexample_wheelFourGraph`), which admits a weight-5 MRDF satisfying
  literal (i) and (ii) despite $\gamma_R^\star(W_4) \ne \gamma_{pR}^\star(W_4)$.
- Proof note in Claim 2 Case 1 (`main.tex` L204–211): deleting `{u, u', v, v'}` handles `u' = v'`
  since `|{u, u', v, v'}| ≤ 4` while three distinct deleted edges contribute weight
  `1 + 2 + 2 = 5`, and pushing bridge-edge weights onto remaining neighbors via
  `restrictDeleteVertices` covers any `E_2`-edge between `{u', v'}` and `V \ S`.
-/

public section

namespace Papers.arxiv_2106_01539

open SimpleGraph

/-! ### 1. Sym2 and Cardinality Utilities -/

private lemma exists_adj_eq_of_mem_edgeSet {V : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) {u : V} (hu : u ∈ (e : Sym2 V)) :
    ∃ w : V, G.Adj u w ∧ (e : Sym2 V) = s(u, w) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact ⟨b, hs, rfl⟩
  · exact ⟨a, hs.symm, Sym2.eq_swap⟩

private lemma sym2_eq_of_mem_of_mem_of_ne {V : Type*} {s : Sym2 V} {u v : V}
    (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) : s = s(u, v) := by
  induction s using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact absurd rfl huv
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl huv

private lemma edgeSet_sym2_nonempty {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ z : V, z ∈ (e : Sym2 V) := by
  rcases e with ⟨s, _⟩
  induction s using Sym2.ind with | _ a _ =>
  exact ⟨a, by simp⟩

private lemma card_subtype_notMem_add_card {V : Type*} [Fintype V]
    (S : Finset V) [Fintype {v : V // v ∉ (S : Set V)}] :
    Fintype.card {v : V // v ∉ (S : Set V)} + S.card = Fintype.card V := by
  classical
  have hcard : Fintype.card {v : V // v ∉ (S : Set V)} =
      (Finset.univ.filter fun v : V ↦ v ∉ (S : Set V)).card := by
    convert Fintype.card_subtype (fun v : V ↦ v ∉ (S : Set V))
  have hsub : Finset.univ.filter (fun v : V ↦ v ∉ (S : Set V)) = Finset.univ \ S := by
    ext v
    simp
  rw [hcard, hsub, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  omega

/-! ### 2. Universal Weight-Pushing Vertex-Deletion Restriction -/

section VertexDeletionRestriction

/-- Weight-pushing restriction of an MRDF `f` on `G` to `deleteVertices G S`: interior vertices
and edges retain their `f`-values, while each surviving vertex `x ∉ S` absorbs the weights of
deleted bridge edges `s(x, y)` (`y ∈ S`), capped at `2`. -/
def restrictDeleteVertices {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V ⊕ G.edgeSet → ℕ) :
    {v : V // v ∉ (S : Set V)} ⊕ (deleteVertices G (S : Set V)).edgeSet → ℕ
  | .inl x =>
      min 2 (f (.inl x.1) +
        ∑ y ∈ S, if h : G.Adj x.1 y then f (.inr ⟨s(x.1, y), G.mem_edgeSet.mpr h⟩) else 0)
  | .inr e' => f (.inr (deleteVerticesEdgeLift G (S : Set V) e'))

@[simp]
lemma restrictDeleteVertices_apply_inl {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V ⊕ G.edgeSet → ℕ) (x : {v : V // v ∉ (S : Set V)}) :
    restrictDeleteVertices G S f (.inl x) =
      min 2 (f (.inl x.1) +
        ∑ y ∈ S, if h : G.Adj x.1 y then f (.inr ⟨s(x.1, y), G.mem_edgeSet.mpr h⟩) else 0) := by
  rfl

@[simp]
lemma restrictDeleteVertices_apply_inr {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V ⊕ G.edgeSet → ℕ) (e' : (deleteVertices G (S : Set V)).edgeSet) :
    restrictDeleteVertices G S f (.inr e') =
      f (.inr (deleteVerticesEdgeLift G (S : Set V) e')) := by
  rfl

/-- The weight-pushing restriction `restrictDeleteVertices` preserves `IsMiddleRomanDom`. -/
theorem restrictDeleteVertices_isMiddleRomanDom {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {f : V ⊕ G.edgeSet → ℕ} (hf : IsMiddleRomanDom G f) :
    IsMiddleRomanDom (deleteVertices G (S : Set V)) (restrictDeleteVertices G S f) := by
  classical
  rw [isMiddleRomanDom_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | e')
    · simp [restrictDeleteVertices_apply_inl]
    · simp only [restrictDeleteVertices_apply_inr]
      exact hf.le_two _
  · intro x hx0
    simp only [restrictDeleteVertices_apply_inl, Nat.min_eq_zero_iff] at hx0
    rcases hx0 with h2 | hadd
    · omega
    · have hfx0 : f (.inl x.1) = 0 := by omega
      have hbr0 : ∑ y ∈ S,
          (if h : G.Adj x.1 y then f (.inr ⟨s(x.1, y), G.mem_edgeSet.mpr h⟩) else 0) = 0 := by
        omega
      obtain ⟨e, hxe, he2⟩ := hf.exists_incident_eq_two hfx0
      have hall : ∀ z ∈ (e : Sym2 V), z ∉ (S : Set V) := by
        intro z hze hzS
        rcases eq_or_ne z x.1 with rfl | hzx
        · exact x.2 hzS
        · have he_eq : (e : Sym2 V) = s(x.1, z) := sym2_eq_of_mem_of_mem_of_ne hxe hze hzx.symm
          have hadj : G.Adj x.1 z := G.mem_edgeSet.mp (he_eq ▸ e.2)
          have hterm_le :
              (if h : G.Adj x.1 z then f (.inr ⟨s(x.1, z), G.mem_edgeSet.mpr h⟩) else 0) ≤
                ∑ y ∈ S,
                  if h : G.Adj x.1 y then f (.inr ⟨s(x.1, y), G.mem_edgeSet.mpr h⟩) else 0 :=
            Finset.single_le_sum
              (fun y _ ↦ Nat.zero_le
                (if h : G.Adj x.1 y then f (.inr ⟨s(x.1, y), G.mem_edgeSet.mpr h⟩) else 0))
              (hzS : z ∈ S)
          have he_sub : (⟨s(x.1, z), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) = e :=
            Subtype.ext he_eq.symm
          split_ifs at hterm_le
          rw [he_sub, he2, hbr0] at hterm_le; omega
      obtain ⟨e', rfl⟩ := exists_deleteVerticesEdgeLift_of_forall e hall
      exact ⟨e', (mem_deleteVerticesEdgeLift_iff e' x).mp hxe, by simp [he2]⟩
  · intro e' he'0
    simp only [restrictDeleteVertices_apply_inr] at he'0
    let e := deleteVerticesEdgeLift G (S : Set V) e'
    rcases hf.exists_incident_or_adj_eq_two he'0 with
      ⟨v, hve, hv2⟩ | ⟨e₁, hne, ⟨v, hve, hve₁⟩, he₁2⟩
    · have hvS : v ∉ (S : Set V) := notMem_of_mem_deleteVerticesEdgeLift hve
      let x : {u : V // u ∉ (S : Set V)} := ⟨v, hvS⟩
      refine Or.inl ⟨x, (mem_deleteVerticesEdgeLift_iff e' x).mp hve, ?_⟩
      simp only [restrictDeleteVertices_apply_inl]
      have hx2 : f (.inl x.1) = 2 := hv2
      exact min_eq_left (by omega)
    · have hvS : v ∉ (S : Set V) := notMem_of_mem_deleteVerticesEdgeLift hve
      let x : {u : V // u ∉ (S : Set V)} := ⟨v, hvS⟩
      obtain ⟨w, hvw, he₁_eq⟩ := exists_adj_eq_of_mem_edgeSet e₁ hve₁
      by_cases hwS : w ∈ S
      · refine Or.inl ⟨x, (mem_deleteVerticesEdgeLift_iff e' x).mp hve, ?_⟩
        simp only [restrictDeleteVertices_apply_inl]
        have hterm_le :
            (if h : G.Adj x.1 w then f (.inr ⟨s(x.1, w), G.mem_edgeSet.mpr h⟩) else 0) ≤
              ∑ y ∈ S,
                if h : G.Adj x.1 y then f (.inr ⟨s(x.1, y), G.mem_edgeSet.mpr h⟩) else 0 :=
          Finset.single_le_sum
            (fun y _ ↦ Nat.zero_le
              (if h : G.Adj x.1 y then f (.inr ⟨s(x.1, y), G.mem_edgeSet.mpr h⟩) else 0))
            hwS
        have he₁_sub : (⟨s(x.1, w), G.mem_edgeSet.mpr hvw⟩ : G.edgeSet) = e₁ :=
          Subtype.ext he₁_eq.symm
        split_ifs at hterm_le with hvw'
        · rw [he₁_sub, he₁2] at hterm_le; exact min_eq_left (by omega)
        · exact absurd hvw hvw'
      · have hall : ∀ z ∈ (e₁ : Sym2 V), z ∉ (S : Set V) := fun z hz ↦ by
          rw [he₁_eq] at hz
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        obtain ⟨e₁', he₁'⟩ := exists_deleteVerticesEdgeLift_of_forall e₁ hall
        refine Or.inr ⟨e₁', fun heq ↦ hne (heq ▸ he₁'), ⟨x, ?_, ?_⟩, ?_⟩
        · exact (mem_deleteVerticesEdgeLift_iff e' x).mp hve
        · exact (mem_deleteVerticesEdgeLift_iff e₁' x).mp (he₁'.symm ▸ hve₁)
        · simp only [restrictDeleteVertices_apply_inr, he₁', he₁2]

/-- Total weight inequality for `restrictDeleteVertices`: the restricted weight on
`deleteVertices G S` plus the deleted vertex weights on `S` and internal edge weights on `S` is at
most `middleWeight G f`. -/
theorem restrictDeleteVertices_weight_add_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (f : V ⊕ G.edgeSet → ℕ) :
    middleWeight (deleteVertices G (S : Set V)) (restrictDeleteVertices G S f) +
        (∑ v ∈ S, f (.inl v)) +
        (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ∀ z ∈ (e : Sym2 V), z ∈ S), f (.inr e)) ≤
      middleWeight G f := by
  let _ : Fintype (deleteVertices G (S : Set V)).edgeSet :=
    Fintype.ofFinite (deleteVertices G (S : Set V)).edgeSet
  let br (x : {v : V // v ∉ (S : Set V)}) : ℕ :=
    ∑ y ∈ S, if h : G.Adj x.1 y then f (.inr ⟨s(x.1, y), G.mem_edgeSet.mpr h⟩) else 0
  have hV_split :
      (∑ x : {v : V // v ∉ (S : Set V)}, restrictDeleteVertices G S f (.inl x)) +
          (∑ v ∈ S, f (.inl v)) ≤
        (∑ v : V, f (.inl v)) + ∑ x : {v : V // v ∉ (S : Set V)}, br x := by
    have hmin : ∑ x : {v : V // v ∉ (S : Set V)}, restrictDeleteVertices G S f (.inl x) ≤
        (∑ x : {v : V // v ∉ (S : Set V)}, f (.inl x.1)) +
          ∑ x : {v : V // v ∉ (S : Set V)}, br x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ ↦ min_le_right _ _
    have hV_disj :
        Disjoint (Finset.univ.image (Subtype.val : {v : V // v ∉ (S : Set V)} → V)) S :=
      Finset.disjoint_left.mpr fun v hv hvS ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
        exact x.2 hvS
    have hV_img : ∑ x : {v : V // v ∉ (S : Set V)}, f (.inl x.1) =
        ∑ v ∈ Finset.univ.image (Subtype.val : {v : V // v ∉ (S : Set V)} → V), f (.inl v) := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
    have hV_le :
        (∑ x : {v : V // v ∉ (S : Set V)}, f (.inl x.1)) + (∑ v ∈ S, f (.inl v)) ≤
          ∑ v : V, f (.inl v) := by
      rw [hV_img, ← Finset.sum_union hV_disj]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega
  let P_br : Finset ({v : V // v ∉ (S : Set V)} × V) :=
    (Finset.univ ×ˢ S).filter (fun p ↦ G.Adj p.1.1 p.2)
  let brEdge : (p : P_br) → G.edgeSet := fun p ↦
    ⟨s(p.1.1.1, p.1.2), G.mem_edgeSet.mpr (Finset.mem_filter.mp p.2).2⟩
  have hbrEdge_inj : Function.Injective brEdge := by
    rintro ⟨⟨x₁, y₁⟩, hp₁⟩ ⟨⟨x₂, y₂⟩, hp₂⟩ heq
    have hy₂ : y₂ ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨hx, hy⟩ | ⟨hxy, _⟩
    · exact Subtype.ext (Prod.ext (Subtype.ext hx) hy)
    · exact absurd (hxy ▸ hy₂) x₁.2
  let E_br : Finset G.edgeSet := P_br.attach.image brEdge
  have hbr_eq : ∑ x : {v : V // v ∉ (S : Set V)}, br x = ∑ e ∈ E_br, f (.inr e) := by
    let g : {v : V // v ∉ (S : Set V)} × V → ℕ := fun p ↦
      if h : G.Adj p.1.1 p.2 then f (.inr ⟨s(p.1.1, p.2), G.mem_edgeSet.mpr h⟩) else 0
    have h1 : ∑ x : {v : V // v ∉ (S : Set V)}, br x =
        ∑ p ∈ (Finset.univ ×ˢ S : Finset ({v : V // v ∉ (S : Set V)} × V)), g p :=
      (Finset.sum_product Finset.univ S g).symm
    have hfilt : ∑ p ∈ P_br, g p =
        ∑ p ∈ (Finset.univ ×ˢ S : Finset ({v : V // v ∉ (S : Set V)} × V)), g p := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ S) (fun p ↦ G.Adj p.1.1 p.2)]
      have hzero :
          ∑ p ∈ (Finset.univ ×ˢ S).filter (fun p ↦ ¬ G.Adj p.1.1 p.2), g p = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        dsimp only [g]
        split_ifs with hadj
        · exact absurd hadj (Finset.mem_filter.mp hp).2
        · rfl
      rw [hzero, add_zero]
    have h2 : ∑ p ∈ P_br, g p = ∑ p ∈ P_br.attach, f (.inr (brEdge p)) := by
      rw [← Finset.sum_attach P_br g]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [g, brEdge]
      split_ifs with hadj
      · rfl
      · exact absurd (Finset.mem_filter.mp p.2).2 hadj
    have h3 : ∑ e ∈ E_br, f (.inr e) = ∑ p ∈ P_br.attach, f (.inr (brEdge p)) :=
      Finset.sum_image (f := fun e ↦ f (.inr e)) fun _ _ _ _ h ↦ hbrEdge_inj h
    omega
  let E_int : Finset G.edgeSet := Finset.univ.image (deleteVerticesEdgeLift G (S : Set V))
  let E_S : Finset G.edgeSet :=
    Finset.univ.filter (fun e : G.edgeSet ↦ ∀ z ∈ (e : Sym2 V), z ∈ S)
  have hE_int_eq : ∑ e' : (deleteVertices G (S : Set V)).edgeSet,
      restrictDeleteVertices G S f (.inr e') = ∑ e ∈ E_int, f (.inr e) := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun _ _ ↦ rfl
    · exact fun _ _ _ _ h ↦ deleteVerticesEdgeLift_injective G (S : Set V) h
  have hd_int_br : Disjoint E_int E_br := Finset.disjoint_left.mpr fun e he_int he_br ↦ by
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he_int
    obtain ⟨p, _, hp_eq⟩ := Finset.mem_image.mp he_br
    have hyS : p.1.2 ∈ (S : Set V) := (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).2
    exact notMem_of_mem_deleteVerticesEdgeLift (hp_eq ▸ by simp [brEdge] :
      p.1.2 ∈ (deleteVerticesEdgeLift G (S : Set V) e' : Sym2 V)) hyS
  have hd_int_S : Disjoint E_int E_S := Finset.disjoint_left.mpr fun e he_int he_S ↦ by
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he_int
    obtain ⟨z, hz⟩ := edgeSet_sym2_nonempty (deleteVerticesEdgeLift G (S : Set V) e')
    exact notMem_of_mem_deleteVerticesEdgeLift hz ((Finset.mem_filter.mp he_S).2 z hz)
  have hd_br_S : Disjoint E_br E_S := Finset.disjoint_left.mpr fun e he_br he_S ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he_br
    exact p.1.1.2 ((Finset.mem_filter.mp he_S).2 p.1.1.1 (by simp [brEdge]))
  have hE_le : (∑ x : {v : V // v ∉ (S : Set V)}, br x) +
      (∑ e' : (deleteVertices G (S : Set V)).edgeSet, restrictDeleteVertices G S f (.inr e')) +
      (∑ e ∈ E_S, f (.inr e)) ≤ ∑ e : G.edgeSet, f (.inr e) := by
    rw [hbr_eq, hE_int_eq, add_assoc, ← Finset.sum_union hd_int_S,
      ← Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd_int_br.symm, hd_br_S⟩)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  rw [middleWeight_eq_sum_add (deleteVertices G (S : Set V)) (restrictDeleteVertices G S f),
    middleWeight_eq_sum_add G f]
  change _ + _ + (∑ e ∈ E_S, f (.inr e)) ≤ _
  omega

/-- Decidability-free existential packaging of `restrictDeleteVertices` for vertex-deletion
contradiction arguments. -/
lemma exists_deleteVertices_mrdf_weight_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (E : Finset G.edgeSet) (hE : ∀ e ∈ E, ∀ z ∈ (e : Sym2 V), z ∈ S)
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsMiddleRomanDom G f) :
    ∃ g : {v : V // v ∉ (S : Set V)} ⊕ (deleteVertices G (S : Set V)).edgeSet → ℕ,
      IsMiddleRomanDom (deleteVertices G (S : Set V)) g ∧
        ∀ [Fintype {v : V // v ∉ (S : Set V)}],
          middleWeight (deleteVertices G (S : Set V)) g + (∑ v ∈ S, f (.inl v)) +
            (∑ e ∈ E, f (.inr e)) ≤
          middleWeight G f := by
  classical
  refine ⟨restrictDeleteVertices G S f, restrictDeleteVertices_isMiddleRomanDom G S hf, ?_⟩
  intro instF
  have hsub : E ⊆ Finset.univ.filter (fun e : G.edgeSet ↦ ∀ z ∈ (e : Sym2 V), z ∈ S) :=
    fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ e, hE e he⟩
  have hE_le : ∑ e ∈ E, f (.inr e) ≤
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ∀ z ∈ (e : Sym2 V), z ∈ S), f (.inr e) :=
    Finset.sum_le_sum_of_subset hsub
  have hmain := restrictDeleteVertices_weight_add_le G S f
  have hinst : instF = Subtype.fintype (fun v : V ↦ v ∉ (S : Set V)) := Subsingleton.elim _ _
  subst hinst
  omega

end VertexDeletionRestriction

/-! ### 3. Structural Claims on Minimizing PMRDFs -/

section Claims

private lemma card_sub_add_weight_le_of_isMin {V : Type*} [Fintype V]
    {G : SimpleGraph V} {f : V ⊕ G.edgeSet → ℕ} (hf : IsMinMiddleRomanDom G f)
    (S : Finset V) (E : Finset G.edgeSet) (hE : ∀ e ∈ E, ∀ z ∈ (e : Sym2 V), z ∈ S) :
    Fintype.card V - S.card + (∑ v ∈ S, f (.inl v)) + (∑ e ∈ E, f (.inr e)) ≤ Fintype.card V := by
  classical
  obtain ⟨g, hg, hle⟩ := exists_deleteVertices_mrdf_weight_le G S E hE hf.isMiddleRomanDom
  have hcard_le : Fintype.card {v : V // v ∉ (S : Set V)} ≤
      middleWeight (deleteVertices G (S : Set V)) g := hg.card_le_weight
  have hcard_eq : Fintype.card {v : V // v ∉ (S : Set V)} = Fintype.card V - S.card := by
    have h := card_subtype_notMem_add_card S
    omega
  have hwt := hf.weight_eq
  rw [middleRomanDomNumber_eq_card] at hwt
  have hle' := hle
  omega

/-- Every vertex receives weight at most `1` under any minimum middle Roman dominating function.
-/
theorem claim1_vertexLevel_two_eq_empty {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hf : IsMinMiddleRomanDom G f) :
    vertexLevel f 2 = ∅ := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_vertexLevel_iff] at hv
  have h := card_sub_add_weight_le_of_isMin hf {v} ∅ (by simp)
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  simp only [Finset.card_singleton, Finset.sum_singleton, Finset.sum_empty, add_zero, hv] at h
  omega

private lemma claim2_zero_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hpf : IsPerfectMiddleRomanDom G f) (hf : IsMinMiddleRomanDom G f)
    {e₀ : G.edgeSet} (he₀ : f (.inr e₀) = 1) {u v : V} (he_eq : (e₀ : Sym2 V) = s(u, v))
    (hu0 : f (.inl u) = 0) (hv1 : f (.inl v) = 1) : False := by
  classical
  obtain ⟨e₁, ⟨hu_e₁, he₁2⟩, _⟩ := hpf.existsUnique_incident_eq_two hu0
  obtain ⟨u', _, he₁_eq⟩ := exists_adj_eq_of_mem_edgeSet e₁ hu_e₁
  have he₀_ne₁ : e₀ ≠ e₁ := fun h ↦ by rw [← h, he₀] at he₁2; omega
  let S : Finset V := {u, u', v}
  let E : Finset G.edgeSet := {e₀, e₁}
  have hS_card : S.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
  have hE_sub : ∀ e' ∈ E, ∀ z ∈ (e' : Sym2 V), z ∈ S := fun e' he' z hz ↦ by
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl
    · rw [he_eq] at hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]
    · rw [he₁_eq] at hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]
  have hv_sum : 1 ≤ ∑ x ∈ S, f (.inl x) :=
    hv1 ▸ Finset.single_le_sum (fun x _ ↦ Nat.zero_le (f (.inl x))) (by simp [S])
  have hE_sum : ∑ e' ∈ E, f (.inr e') = 3 := by
    simp only [E]
    rw [Finset.sum_insert (by simp [he₀_ne₁]), Finset.sum_singleton, he₀, he₁2]
  have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have h := card_sub_add_weight_le_of_isMin hf S E hE_sub
  rw [hE_sum] at h
  omega

/-- Under a minimizing perfect middle Roman dominating function, no edge receives weight `1`. -/
theorem claim2_edgeLevel_one_eq_empty {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hpf : IsPerfectMiddleRomanDom G f) (hf : IsMinMiddleRomanDom G f) :
    edgeLevel f 1 = ∅ := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_edgeLevel_iff] at he
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ u v =>
  let e₀ : G.edgeSet := ⟨s(u, v), hs⟩
  change f (.inr e₀) = 1 at he
  have huv : u ≠ v := hs.ne
  have hV2 : vertexLevel f 2 = ∅ := claim1_vertexLevel_two_eq_empty hf
  have hu_le : f (.inl u) ≤ 2 := hpf.le_two (.inl u)
  have hv_le : f (.inl v) ≤ 2 := hpf.le_two (.inl v)
  have hu_ne2 : f (.inl u) ≠ 2 := fun h ↦ by
    have : u ∈ vertexLevel f 2 := (mem_vertexLevel_iff f 2 u).mpr h
    rw [hV2] at this; exact this
  have hv_ne2 : f (.inl v) ≠ 2 := fun h ↦ by
    have : v ∈ vertexLevel f 2 := (mem_vertexLevel_iff f 2 v).mpr h
    rw [hV2] at this; exact this
  have hu_cases : f (.inl u) = 0 ∨ f (.inl u) = 1 := by omega
  have hv_cases : f (.inl v) = 0 ∨ f (.inl v) = 1 := by omega
  rcases hu_cases with hu0 | hu1 <;> rcases hv_cases with hv0 | hv1
  · obtain ⟨e₁, ⟨hu_e₁, he₁2⟩, _⟩ := hpf.existsUnique_incident_eq_two hu0
    obtain ⟨e₂, ⟨hv_e₂, he₂2⟩, _⟩ := hpf.existsUnique_incident_eq_two hv0
    obtain ⟨u', _, he₁_eq⟩ := exists_adj_eq_of_mem_edgeSet e₁ hu_e₁
    obtain ⟨v', _, he₂_eq⟩ := exists_adj_eq_of_mem_edgeSet e₂ hv_e₂
    have he₀_ne₁ : e₀ ≠ e₁ := fun h ↦ by rw [← h, he] at he₁2; omega
    have he₀_ne₂ : e₀ ≠ e₂ := fun h ↦ by rw [← h, he] at he₂2; omega
    have he₁_ne₂ : e₁ ≠ e₂ := fun h ↦
      he₀_ne₂ (Subtype.ext (sym2_eq_of_mem_of_mem_of_ne (h ▸ hu_e₁) hv_e₂ huv).symm)
    let S : Finset V := {u, u', v, v'}
    let E : Finset G.edgeSet := {e₀, e₁, e₂}
    have hS_card : S.card ≤ 4 := (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
    have hE_sub : ∀ e' ∈ E, ∀ z ∈ (e' : Sym2 V), z ∈ S := fun e' he' z hz ↦ by
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl | rfl
      · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]
      · rw [he₁_eq] at hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]
      · rw [he₂_eq] at hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]
    have hE_sum : ∑ e' ∈ E, f (.inr e') = 5 := by
      simp only [E]
      rw [Finset.sum_insert (by simp [he₀_ne₁, he₀_ne₂]),
        Finset.sum_insert (by simp [he₁_ne₂]), Finset.sum_singleton, he, he₁2, he₂2]
      rfl
    have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have h := card_sub_add_weight_le_of_isMin hf S E hE_sub
    rw [hE_sum] at h
    omega
  · exact claim2_zero_one hpf hf he rfl hu0 hv1
  · exact claim2_zero_one hpf hf he Sym2.eq_swap hv0 hu1
  · let S : Finset V := {u, v}
    let E : Finset G.edgeSet := {e₀}
    have hS_card : S.card = 2 := Finset.card_pair huv
    have hE_sub : ∀ e' ∈ E, ∀ z ∈ (e' : Sym2 V), z ∈ S := fun e' he' z hz ↦ by
      rw [Finset.mem_singleton.mp he'] at hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]
    have hS_sum : ∑ x ∈ S, f (.inl x) = 2 := by
      simp only [S]
      rw [Finset.sum_pair huv, hu1, hv1]
    have hE_sum : ∑ e' ∈ E, f (.inr e') = 1 := by simp [E, he]
    have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have h := card_sub_add_weight_le_of_isMin hf S E hE_sub
    rw [hS_card, hS_sum, hE_sum] at h
    omega

/-- Under any minimum MRDF, every vertex incident to an edge of weight `2` has weight `0`. -/
theorem claim3_mem_vertexLevel_zero_of_mem_edgeLevel_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} {f : V ⊕ G.edgeSet → ℕ} (hf : IsMinMiddleRomanDom G f)
    {e : G.edgeSet} (he : e ∈ edgeLevel f 2) {v : V} (hv : v ∈ (e : Sym2 V)) :
    v ∈ vertexLevel f 0 := by
  classical
  rw [mem_edgeLevel_iff] at he
  rw [mem_vertexLevel_iff]
  by_contra hv0
  obtain ⟨w, hvw, he_eq⟩ := exists_adj_eq_of_mem_edgeSet e hv
  let S : Finset V := {v, w}
  let E : Finset G.edgeSet := {e}
  have hS_card : S.card = 2 := Finset.card_pair hvw.ne
  have hE_sub : ∀ e' ∈ E, ∀ z ∈ (e' : Sym2 V), z ∈ S := fun e' he' z hz ↦ by
    rw [Finset.mem_singleton.mp he', he_eq] at hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]
  have hv_sum : 1 ≤ ∑ x ∈ S, f (.inl x) := by
    have hle : f (.inl v) ≤ ∑ x ∈ S, f (.inl x) :=
      Finset.single_le_sum (fun x _ ↦ Nat.zero_le (f (.inl x))) (by simp [S])
    omega
  have hE_sum : ∑ e' ∈ E, f (.inr e') = 2 := by simp [E, he]
  have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have h := card_sub_add_weight_le_of_isMin hf S E hE_sub
  rw [hS_card, hE_sum] at h
  omega

/-- Under a minimizing PMRDF, every edge adjacent in the line graph to an edge of weight `2`
has weight `0`. -/
theorem claim4_mem_edgeLevel_zero_of_adj_edgeLevel_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} {f : V ⊕ G.edgeSet → ℕ} (hpf : IsPerfectMiddleRomanDom G f)
    (hf : IsMinMiddleRomanDom G f) {e e' : G.edgeSet} (he : e ∈ edgeLevel f 2)
    (hadj : G.lineGraph.Adj e e') :
    e' ∈ edgeLevel f 0 := by
  rw [mem_edgeLevel_iff]
  have hle : f (.inr e') ≤ 2 := hpf.le_two (.inr e')
  have hne1 : f (.inr e') ≠ 1 := fun h1 ↦ by
    have hmem : e' ∈ edgeLevel f 1 := (mem_edgeLevel_iff f 1 e').mpr h1
    rw [claim2_edgeLevel_one_eq_empty hpf hf] at hmem
    exact hmem
  have hne2 : f (.inr e') ≠ 2 := fun h2 ↦ by
    obtain ⟨hne, v, hve, hve'⟩ := lineGraph_adj_iff_exists.mp hadj
    have hv0 : f (.inl v) = 0 :=
      (mem_vertexLevel_iff f 0 v).mp
        (claim3_mem_vertexLevel_zero_of_mem_edgeLevel_two hf he hve)
    obtain ⟨e₀, _, huniq⟩ := hpf.existsUnique_incident_eq_two hv0
    exact hne ((huniq e ⟨hve, (mem_edgeLevel_iff f 2 e).mp he⟩).trans
      (huniq e' ⟨hve', h2⟩).symm)
  omega

/-- Under a minimizing PMRDF, if `u` is incident to an edge `e` of weight `2` and `uw` is any
other edge incident to `u`, then `w` receives weight `1`. -/
theorem claim5_adj_mem_vertexLevel_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hpf : IsPerfectMiddleRomanDom G f) (hf : IsMinMiddleRomanDom G f)
    {e : G.edgeSet} (he : e ∈ edgeLevel f 2) {u w : V} (hu : u ∈ (e : Sym2 V))
    (huw : G.Adj u w) (hne : s(u, w) ≠ (e : Sym2 V)) :
    w ∈ vertexLevel f 1 := by
  rw [mem_vertexLevel_iff]
  let e' : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr huw⟩
  have hne_edge : e ≠ e' := fun h ↦ hne (congrArg Subtype.val h.symm)
  have hadj : G.lineGraph.Adj e e' :=
    lineGraph_adj_iff_exists.mpr ⟨hne_edge, u, hu, by simp [e']⟩
  have he'0 : f (.inr e') = 0 :=
    (mem_edgeLevel_iff f 0 e').mp
      (claim4_mem_edgeLevel_zero_of_adj_edgeLevel_two hpf hf he hadj)
  have hw_le : f (.inl w) ≤ 2 := hpf.le_two (.inl w)
  have hw_ne2 : f (.inl w) ≠ 2 := fun h2 ↦ by
    have hmem : w ∈ vertexLevel f 2 := (mem_vertexLevel_iff f 2 w).mpr h2
    rw [claim1_vertexLevel_two_eq_empty hf] at hmem
    exact hmem
  have hw_ne0 : f (.inl w) ≠ 0 := fun h0 ↦ by
    obtain ⟨e'', ⟨hw_e'', he''2⟩, _⟩ := hpf.existsUnique_incident_eq_two h0
    have he'_ne'' : e' ≠ e'' := fun h ↦ by rw [← h, he'0] at he''2; omega
    have hadj_e : G.middleGraph.Adj (.inr e') (.inr e) :=
      (G.middleGraph_adj_inr_inr_iff_lineGraph e' e).mpr hadj.symm
    have hadj_e'' : G.middleGraph.Adj (.inr e') (.inr e'') :=
      (G.middleGraph_adj_inr_inr_iff_lineGraph e' e'').mpr
        (lineGraph_adj_iff_exists.mpr ⟨he'_ne'', w, by simp [e'], hw_e''⟩)
    obtain ⟨y, _, huniq⟩ := hpf.existsUnique_adj_middleGraph_eq_two he'0
    have hee'' : e = e'' := Sum.inr.inj ((huniq (.inr e) ⟨hadj_e,
      (mem_edgeLevel_iff f 2 e).mp he⟩).trans (huniq (.inr e'') ⟨hadj_e'', he''2⟩).symm)
    exact hne (sym2_eq_of_mem_of_mem_of_ne hu (hee'' ▸ hw_e'') huw.ne).symm
  omega

/-- Under a minimizing PMRDF, deleting all vertices incident to edges of weight `2` leaves an
edgeless graph. -/
theorem claim6_deleteVertices_edgeLevel_two_eq_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : V ⊕ G.edgeSet → ℕ} (hpf : IsPerfectMiddleRomanDom G f) (hf : IsMinMiddleRomanDom G f) :
    deleteVertices G {u : V | ∃ e ∈ edgeLevel f 2, u ∈ (e : Sym2 V)} = ⊥ := by
  let T : Set V := {u : V | ∃ e ∈ edgeLevel f 2, u ∈ (e : Sym2 V)}
  ext x y
  simp only [deleteVertices_adj, bot_adj, iff_false]
  intro hxy
  let e₀ : G.edgeSet := ⟨s(x.1, y.1), G.mem_edgeSet.mpr hxy⟩
  have hne2 : f (.inr e₀) ≠ 2 := fun h2 ↦
    x.2 ⟨e₀, (mem_edgeLevel_iff f 2 e₀).mpr h2, by simp [e₀]⟩
  have hne1 : f (.inr e₀) ≠ 1 := fun h1 ↦ by
    have hmem : e₀ ∈ edgeLevel f 1 := (mem_edgeLevel_iff f 1 e₀).mpr h1
    rw [claim2_edgeLevel_one_eq_empty hpf hf] at hmem
    exact hmem
  have h0 : f (.inr e₀) = 0 := by have hle := hpf.le_two (.inr e₀); omega
  rcases hf.isMiddleRomanDom.exists_incident_or_adj_eq_two h0 with
    ⟨v, _, hv2⟩ | ⟨e', _, ⟨v, hve₀, hve'⟩, he'2⟩
  · have hmem : v ∈ vertexLevel f 2 := (mem_vertexLevel_iff f 2 v).mpr hv2
    rw [claim1_vertexLevel_two_eq_empty hf] at hmem
    exact hmem
  · have hvT : v ∈ T := ⟨e', (mem_edgeLevel_iff f 2 e').mpr he'2, hve'⟩
    simp only [e₀, Sym2.mem_iff] at hve₀
    rcases hve₀ with rfl | rfl
    · exact x.2 hvT
    · exact y.2 hvT

end Claims

/-! ### 4. Repaired Characterization Theorem -/

section Characterization

/-- Repaired characterization of finite graphs with $\gamma_R^\star(G) = \gamma_{pR}^\star(G)$:
equality holds if and only if there exists a minimum middle Roman dominating function `f`
such that every edge $uw \notin E_2^f$ incident to a vertex $u$ of some $e \in E_2^f$ has
$w \in V_1^f$, and deleting all vertices incident to edges in $E_2^f$ leaves an edgeless graph. -/
theorem middleRomanDomNumber_eq_perfectMiddleRomanDomNumber_iff
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    middleRomanDomNumber G = perfectMiddleRomanDomNumber G ↔
      ∃ f : V ⊕ G.edgeSet → ℕ, IsMinMiddleRomanDom G f ∧
        (∀ (e : G.edgeSet) (u w : V),
          e ∈ edgeLevel f 2 → u ∈ (e : Sym2 V) → G.Adj u w →
            s(u, w) ≠ (e : Sym2 V) → w ∈ vertexLevel f 1) ∧
        deleteVertices G {u : V | ∃ e ∈ edgeLevel f 2, u ∈ (e : Sym2 V)} = ⊥ := by
  constructor
  · intro heq
    obtain ⟨f, hpf, hwt⟩ := exists_isPerfectMiddleRomanDom_weight_eq G
    have hf : IsMinMiddleRomanDom G f :=
      (isMinMiddleRomanDom_iff G f).mpr ⟨hpf.isMiddleRomanDom, hwt.trans heq.symm⟩
    refine ⟨f, hf, ?_, claim6_deleteVertices_edgeLevel_two_eq_bot hpf hf⟩
    intro e u w he hu huw hne
    exact claim5_adj_mem_vertexLevel_one hpf hf he hu huw hne
  · rintro ⟨f, hf, h1, _h2⟩
    refine le_antisymm (middleRomanDomNumber_le_perfectMiddleRomanDomNumber G) ?_
    have hpf : IsPerfectMiddleRomanDom G f := by
      rw [isPerfectMiddleRomanDom_iff]
      refine ⟨hf.isMiddleRomanDom.le_two, ?_, ?_⟩
      · intro v hv0
        obtain ⟨e, hve, he2⟩ := hf.isMiddleRomanDom.exists_incident_eq_two hv0
        refine ⟨e, ⟨hve, he2⟩, fun e' ⟨hve', he'2⟩ ↦ ?_⟩
        by_contra hne
        obtain ⟨w, hvw, he'_eq⟩ := exists_adj_eq_of_mem_edgeSet e' hve'
        have hsw_ne : s(v, w) ≠ (e : Sym2 V) := fun h ↦ hne (Subtype.ext (he'_eq.trans h))
        have hw1 : f (.inl w) = 1 := (mem_vertexLevel_iff f 1 w).mp
          (h1 e v w ((mem_edgeLevel_iff f 2 e).mpr he2) hve hvw hsw_ne)
        have hw0 : f (.inl w) = 0 := (mem_vertexLevel_iff f 0 w).mp
          (claim3_mem_vertexLevel_zero_of_mem_edgeLevel_two hf
            ((mem_edgeLevel_iff f 2 e').mpr he'2) (by simp [he'_eq]))
        omega
      · intro e he0
        obtain ⟨y, hy2, hadj⟩ := hf.isMiddleRomanDom.isRomanDomination.exists_adj_eq_two he0
        refine ⟨y, ⟨hadj, hy2⟩, fun y' ⟨hadj', hy'2⟩ ↦ ?_⟩
        have hV2 : vertexLevel f 2 = ∅ := claim1_vertexLevel_two_eq_empty hf
        rcases y with v | e₁
        · have hv : v ∈ vertexLevel f 2 := (mem_vertexLevel_iff f 2 v).mpr hy2
          rw [hV2] at hv; exact False.elim hv
        rcases y' with v' | e₂
        · have hv' : v' ∈ vertexLevel f 2 := (mem_vertexLevel_iff f 2 v').mpr hy'2
          rw [hV2] at hv'; exact False.elim hv'
        congr 1
        by_contra hne
        obtain ⟨he_ne₁, u, hue, hue₁⟩ :=
          lineGraph_adj_iff_exists.mp ((G.middleGraph_adj_inr_inr_iff_lineGraph e e₁).mp hadj)
        obtain ⟨he_ne₂, v, hve, hve₂⟩ :=
          lineGraph_adj_iff_exists.mp ((G.middleGraph_adj_inr_inr_iff_lineGraph e e₂).mp hadj')
        rcases eq_or_ne u v with rfl | huv
        · obtain ⟨w, huw, he₂_eq⟩ := exists_adj_eq_of_mem_edgeSet e₂ hve₂
          have hsw_ne : s(u, w) ≠ (e₁ : Sym2 V) := fun h ↦ hne (Subtype.ext (he₂_eq.trans h))
          have hw1 : f (.inl w) = 1 := (mem_vertexLevel_iff f 1 w).mp
            (h1 e₁ u w ((mem_edgeLevel_iff f 2 e₁).mpr hy2) hue₁ huw hsw_ne)
          have hw0 : f (.inl w) = 0 := (mem_vertexLevel_iff f 0 w).mp
            (claim3_mem_vertexLevel_zero_of_mem_edgeLevel_two hf
              ((mem_edgeLevel_iff f 2 e₂).mpr hy'2) (by simp [he₂_eq]))
          omega
        · have he_eq : (e : Sym2 V) = s(u, v) := sym2_eq_of_mem_of_mem_of_ne hue hve huv
          have huv_adj : G.Adj u v := G.mem_edgeSet.mp (he_eq ▸ e.2)
          have hsuv_ne : s(u, v) ≠ (e₁ : Sym2 V) := fun h ↦ he_ne₁ (Subtype.ext (he_eq.trans h))
          have hv1 : f (.inl v) = 1 := (mem_vertexLevel_iff f 1 v).mp
            (h1 e₁ u v ((mem_edgeLevel_iff f 2 e₁).mpr hy2) hue₁ huv_adj hsuv_ne)
          have hv0 : f (.inl v) = 0 := (mem_vertexLevel_iff f 0 v).mp
            (claim3_mem_vertexLevel_zero_of_mem_edgeLevel_two hf
              ((mem_edgeLevel_iff f 2 e₂).mpr hy'2) hve₂)
          omega
    exact (perfectMiddleRomanDomNumber_le_of_isPerfectMiddleRomanDom hpf).trans_eq hf.weight_eq

end Characterization

/-! ### 5. Counterexamples to the Literal Source Equivalence -/

section Counterexamples

private lemma pathGraph_three_adj_zero_one : (pathGraph 3).Adj 0 1 := by
  rw [pathGraph_adj]; simp

private lemma pathGraph_three_adj_one_two : (pathGraph 3).Adj 1 2 := by
  rw [pathGraph_adj]; simp

/-- Refutation of the literal forward implication on `pathGraph 3`: equality
$\gamma_R^\star(P_3) = \gamma_{pR}^\star(P_3)$ holds, yet no minimizing MRDF satisfies both the
unrestricted adjacency condition and the edge-deletion condition. -/
theorem literal_thm_forward_counterexample_pathGraph_three :
    middleRomanDomNumber (pathGraph 3) = perfectMiddleRomanDomNumber (pathGraph 3) ∧
      ¬ ∃ f : Fin 3 ⊕ (pathGraph 3).edgeSet → ℕ,
        IsMinMiddleRomanDom (pathGraph 3) f ∧
          (∀ (e : (pathGraph 3).edgeSet) (u : Fin 3),
            e ∈ edgeLevel f 2 → u ∈ (e : Sym2 (Fin 3)) →
              ∃ w : Fin 3, (pathGraph 3).Adj u w ∧ w ∈ vertexLevel f 1) ∧
          deleteVertices (pathGraph 3)
            {u : Fin 3 | ∃ e ∈ edgeLevel f 2, u ∈ (e : Sym2 (Fin 3))} = ⊥ := by
  classical
  let e₀₁ : (pathGraph 3).edgeSet :=
    ⟨s(0, 1), (pathGraph 3).mem_edgeSet.mpr pathGraph_three_adj_zero_one⟩
  let e₁₂ : (pathGraph 3).edgeSet :=
    ⟨s(1, 2), (pathGraph 3).mem_edgeSet.mpr pathGraph_three_adj_one_two⟩
  have he₀₁_ne : e₀₁ ≠ e₁₂ := fun h ↦ by
    have h0 : (0 : Fin 3) ∈ (e₁₂ : Sym2 (Fin 3)) := h ▸ by simp [e₀₁]
    simp [e₁₂] at h0
  let f₀ : Fin 3 ⊕ (pathGraph 3).edgeSet → ℕ
    | .inl 0 => 1
    | .inl _ => 0
    | .inr e => if e = e₁₂ then 2 else 0
  have hf₀_pmrdf : IsPerfectMiddleRomanDom (pathGraph 3) f₀ := by
    rw [isPerfectMiddleRomanDom_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro (v | e)
      · fin_cases v <;> simp [f₀]
      · dsimp only [f₀]; split_ifs <;> omega
    · intro v hv0
      fin_cases v
      · simp [f₀] at hv0
      all_goals
        refine ⟨e₁₂, ⟨by simp [e₁₂], by simp [f₀]⟩, fun e' ⟨_, he'2⟩ ↦ ?_⟩
        dsimp only [f₀] at he'2; split_ifs at he'2 with heq; exact heq
    · intro e he0
      have he_ne : e ≠ e₁₂ := fun h ↦ by simp [f₀, h] at he0
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      have hed : (⟨s(a, b), hs⟩ : (pathGraph 3).edgeSet) = e₀₁ := by
        rw [mem_edgeSet, pathGraph_adj] at hs
        fin_cases a <;> fin_cases b <;> simp at hs
        · exact Subtype.ext rfl
        · exact Subtype.ext Sym2.eq_swap
        · exact absurd (Subtype.ext rfl) he_ne
        · exact absurd (Subtype.ext Sym2.eq_swap) he_ne
      rw [hed]
      refine ⟨.inr e₁₂, ⟨?_, by simp [f₀]⟩, ?_⟩
      · exact ((pathGraph 3).middleGraph_adj_inr_inr_iff_lineGraph e₀₁ e₁₂).mpr
          (lineGraph_adj_iff_exists.mpr ⟨he₀₁_ne, 1, by simp [e₀₁], by simp [e₁₂]⟩)
      · rintro (v | e') ⟨hadj, hy2⟩
        · have hv : v ∈ (e₀₁ : Sym2 (Fin 3)) :=
            ((pathGraph 3).middleGraph_adj_inr_inl e₀₁ v).mp hadj
          simp only [e₀₁, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> simp [f₀] at hy2
        · dsimp only [f₀] at hy2; split_ifs at hy2 with h; rw [h]
  have hwt0 : middleWeight (pathGraph 3) f₀ = 3 := by
    let _ : Fintype (pathGraph 3).edgeSet := Fintype.ofFinite (pathGraph 3).edgeSet
    rw [middleWeight_eq_sum_add, Fin.sum_univ_three]
    have hV : f₀ (.inl 0) + f₀ (.inl 1) + f₀ (.inl 2) = 1 := by simp [f₀]
    have hE : ∑ e : (pathGraph 3).edgeSet, f₀ (.inr e) = 2 := by simp [f₀]
    omega
  have heq_nums :
      middleRomanDomNumber (pathGraph 3) = perfectMiddleRomanDomNumber (pathGraph 3) := by
    refine le_antisymm (middleRomanDomNumber_le_perfectMiddleRomanDomNumber (pathGraph 3)) ?_
    calc perfectMiddleRomanDomNumber (pathGraph 3) ≤ middleWeight (pathGraph 3) f₀ :=
          perfectMiddleRomanDomNumber_le_of_isPerfectMiddleRomanDom hf₀_pmrdf
      _ = 3 := hwt0
      _ = middleRomanDomNumber (pathGraph 3) := (middleRomanDomNumber_eq_card (pathGraph 3)).symm
  refine ⟨heq_nums, ?_⟩
  rintro ⟨f, hf, h1, h2⟩
  let T : Set (Fin 3) := {u : Fin 3 | ∃ e ∈ edgeLevel f 2, u ∈ (e : Sym2 (Fin 3))}
  have hE2_nonempty : ∃ e : (pathGraph 3).edgeSet, e ∈ edgeLevel f 2 := by
    by_contra! hnone
    have h0T : (0 : Fin 3) ∉ T := fun ⟨e, he, _⟩ ↦ hnone e he
    have h1T : (1 : Fin 3) ∉ T := fun ⟨e, he, _⟩ ↦ hnone e he
    have hadj : (deleteVertices (pathGraph 3) T).Adj ⟨0, h0T⟩ ⟨1, h1T⟩ :=
      (deleteVertices_adj (pathGraph 3) T _ _).mpr pathGraph_three_adj_zero_one
    rw [h2] at hadj; exact hadj
  obtain ⟨e, he⟩ := hE2_nonempty
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have h1_mem : (1 : Fin 3) ∈ (⟨s(a, b), hs⟩ : (pathGraph 3).edgeSet).1 := by
    rw [mem_edgeSet, pathGraph_adj] at hs; fin_cases a <;> fin_cases b <;> simp at hs ⊢
  have hend_mem : (0 : Fin 3) ∈ s(a, b) ∨ (2 : Fin 3) ∈ s(a, b) := by
    rw [mem_edgeSet, pathGraph_adj] at hs; fin_cases a <;> fin_cases b <;> simp at hs ⊢
  have h1_zero : f (.inl 1) = 0 :=
    (mem_vertexLevel_iff f 0 1).mp (claim3_mem_vertexLevel_zero_of_mem_edgeLevel_two hf he h1_mem)
  have kill_end {x : Fin 3} (hx : x ∈ s(a, b)) (hx02 : x = 0 ∨ x = 2) : False := by
    obtain ⟨w, hxw, hw1⟩ := h1 ⟨s(a, b), hs⟩ x he hx
    have hw_eq : w = 1 := by
      rcases hx02 with rfl | rfl <;> rw [pathGraph_adj] at hxw <;> fin_cases w <;> simp at hxw ⊢
    rw [hw_eq, mem_vertexLevel_iff, h1_zero] at hw1
    omega
  rcases hend_mem with h0 | h2m
  · exact kill_end h0 (Or.inl rfl)
  · exact kill_end h2m (Or.inr rfl)

/-- The 4-wheel graph $W_4$ on `Fin 5`, consisting of the 4-cycle `0-1-2-3-0` together with hub
vertex `4` adjacent to `0, 1, 2, 3`. -/
def wheelFourGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 4 ∧ v ≠ 4) ∨ (v = 4 ∧ u ≠ 4) ∨
      (u ≠ 4 ∧ v ≠ 4 ∧ ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨hu, hv, huv⟩
    · exact Or.inr (Or.inl ⟨rfl, hv⟩)
    · exact Or.inl ⟨rfl, hu⟩
    · exact Or.inr (Or.inr ⟨hv, hu, huv.symm⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨hu, _, huv⟩
    · exact hu rfl
    · exact hu rfl
    · fin_cases u <;> simp at hu huv⟩

lemma wheelFourGraph_adj (u v : Fin 5) :
    wheelFourGraph.Adj u v ↔
      (u = 4 ∧ v ≠ 4) ∨ (v = 4 ∧ u ≠ 4) ∨
        (u ≠ 4 ∧ v ≠ 4 ∧ ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val)) :=
  Iff.rfl

private local instance instDecidableRelWheelFourGraphAdj :
    DecidableRel wheelFourGraph.Adj := fun u v ↦
  decidable_of_iff' _ (wheelFourGraph_adj u v)

private def wheelEdgeWitness : Fin 5 → Fin 5 → Fin 5 × Fin 5 × Fin 5 × Fin 5
  | 0, 1 | 1, 0 => (0, 4, 1, 2)
  | 1, 2 | 2, 1 => (1, 4, 2, 3)
  | 2, 3 | 3, 2 => (2, 4, 3, 0)
  | 3, 0 | 0, 3 => (3, 4, 0, 1)
  | 0, 4 | 4, 0 => (0, 1, 4, 2)
  | 1, 4 | 4, 1 => (1, 2, 4, 3)
  | 2, 4 | 4, 2 => (2, 3, 4, 0)
  | 3, 4 | 4, 3 => (3, 0, 4, 1)
  | _, _ => (0, 0, 0, 0)

private lemma wheelEdgeWitness_spec :
    ∀ a b : Fin 5, wheelFourGraph.Adj a b →
      let p := wheelEdgeWitness a b
      (p.1 = a ∨ p.1 = b) ∧ wheelFourGraph.Adj p.1 p.2.1 ∧
        ¬ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) ∧
        (p.2.2.1 = a ∨ p.2.2.1 = b) ∧ wheelFourGraph.Adj p.2.2.1 p.2.2.2 ∧
        ¬ ((p.2.2.1 = a ∧ p.2.2.2 = b) ∨ (p.2.2.1 = b ∧ p.2.2.2 = a)) ∧
        wheelFourGraph.Adj p.2.1 p.2.2.2 := by
  decide

/-- Refutation of the literal backward implication on `wheelFourGraph`: there exists a minimum
MRDF satisfying the literal unrestricted adjacency and vertex-deletion conditions, yet
$\gamma_R^\star(W_4) \ne \gamma_{pR}^\star(W_4)$. -/
theorem literal_thm_backward_counterexample_wheelFourGraph :
    (∃ f : Fin 5 ⊕ wheelFourGraph.edgeSet → ℕ,
      IsMinMiddleRomanDom wheelFourGraph f ∧
        (∀ (e : wheelFourGraph.edgeSet) (u : Fin 5),
          e ∈ edgeLevel f 2 → u ∈ (e : Sym2 (Fin 5)) →
            ∃ w : Fin 5, wheelFourGraph.Adj u w ∧ w ∈ vertexLevel f 1) ∧
        deleteVertices wheelFourGraph
          {u : Fin 5 | ∃ e ∈ edgeLevel f 2, u ∈ (e : Sym2 (Fin 5))} = ⊥) ∧
      middleRomanDomNumber wheelFourGraph ≠ perfectMiddleRomanDomNumber wheelFourGraph := by
  classical
  have hadj01 : wheelFourGraph.Adj 0 1 := by simp [wheelFourGraph_adj]
  have hadj23 : wheelFourGraph.Adj 2 3 := by simp [wheelFourGraph_adj]
  let e₀₁ : wheelFourGraph.edgeSet := ⟨s(0, 1), wheelFourGraph.mem_edgeSet.mpr hadj01⟩
  let e₂₃ : wheelFourGraph.edgeSet := ⟨s(2, 3), wheelFourGraph.mem_edgeSet.mpr hadj23⟩
  have he₀₁_ne : e₀₁ ≠ e₂₃ := fun h ↦ by
    have h0 : (0 : Fin 5) ∈ (e₂₃ : Sym2 (Fin 5)) := h ▸ by simp [e₀₁]
    simp [e₂₃] at h0
  let f₀ : Fin 5 ⊕ wheelFourGraph.edgeSet → ℕ
    | .inl 4 => 1
    | .inl _ => 0
    | .inr e => if e = e₀₁ ∨ e = e₂₃ then 2 else 0
  have hf₀_mrdf : IsMiddleRomanDom wheelFourGraph f₀ := by
    rw [isMiddleRomanDom_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro (v | e)
      · fin_cases v <;> simp [f₀]
      · dsimp only [f₀]; split_ifs <;> omega
    · intro v hv0
      fin_cases v
      · exact ⟨e₀₁, by simp [e₀₁], by simp [f₀]⟩
      · exact ⟨e₀₁, by simp [e₀₁], by simp [f₀]⟩
      · exact ⟨e₂₃, by simp [e₂₃], by simp [f₀]⟩
      · exact ⟨e₂₃, by simp [e₂₃], by simp [f₀]⟩
      · simp [f₀] at hv0
    · intro e he0
      have hne01 : e ≠ e₀₁ := fun h ↦ by simp [f₀, h] at he0
      have hne23 : e ≠ e₂₃ := fun h ↦ by simp [f₀, h] at he0
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      have hab : a ≠ b := (wheelFourGraph.mem_edgeSet.mp hs).ne
      have hex : (0 : Fin 5) ∈ s(a, b) ∨ (1 : Fin 5) ∈ s(a, b) ∨
          (2 : Fin 5) ∈ s(a, b) ∨ (3 : Fin 5) ∈ s(a, b) := by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢
      rcases hex with ha0 | ha1 | ha2 | ha3
      · exact Or.inr ⟨e₀₁, hne01, ⟨0, ha0, by simp [e₀₁]⟩, by simp [f₀]⟩
      · exact Or.inr ⟨e₀₁, hne01, ⟨1, ha1, by simp [e₀₁]⟩, by simp [f₀]⟩
      · exact Or.inr ⟨e₂₃, hne23, ⟨2, ha2, by simp [e₂₃]⟩, by simp [f₀]⟩
      · exact Or.inr ⟨e₂₃, hne23, ⟨3, ha3, by simp [e₂₃]⟩, by simp [f₀]⟩
  have hf₀_wt : middleWeight wheelFourGraph f₀ = 5 := by
    let _ : Fintype wheelFourGraph.edgeSet := Fintype.ofFinite wheelFourGraph.edgeSet
    rw [middleWeight_eq_sum_add, Fin.sum_univ_five]
    have hV : f₀ (.inl 0) + f₀ (.inl 1) + f₀ (.inl 2) + f₀ (.inl 3) + f₀ (.inl 4) = 1 := by
      simp [f₀]
    have hsplit : ∀ e : wheelFourGraph.edgeSet,
        f₀ (.inr e) = (if e = e₀₁ then 2 else 0) + (if e = e₂₃ then 2 else 0) := fun e ↦ by
      dsimp only [f₀]
      by_cases h1 : e = e₀₁ <;> by_cases h2 : e = e₂₃
      · exact absurd (h1.symm.trans h2) he₀₁_ne
      · simp [h1, he₀₁_ne]
      · simp [h2, he₀₁_ne.symm]
      · simp [h1, h2]
    have hE : ∑ e : wheelFourGraph.edgeSet, f₀ (.inr e) = 4 := by
      simp_rw [hsplit, Finset.sum_add_distrib]; simp
    omega
  have hf₀_min : IsMinMiddleRomanDom wheelFourGraph f₀ :=
    isMinMiddleRomanDom_iff_weight_eq_card.mpr ⟨hf₀_mrdf, hf₀_wt⟩
  refine ⟨⟨f₀, hf₀_min, ?_, ?_⟩, ?_⟩
  · intro e u he hu
    have he_mem : e = e₀₁ ∨ e = e₂₃ := by
      rw [mem_edgeLevel_iff] at he; dsimp only [f₀] at he; split_ifs at he with h; exact h
    refine ⟨4, ?_, by simp [f₀]⟩
    rcases he_mem with rfl | rfl <;> simp only [e₀₁, e₂₃, Sym2.mem_iff] at hu <;>
      rcases hu with rfl | rfl <;> simp [wheelFourGraph_adj]
  · let T : Set (Fin 5) := {u : Fin 5 | ∃ e ∈ edgeLevel f₀ 2, u ∈ (e : Sym2 (Fin 5))}
    have hmemT : ∀ v : Fin 5, v ≠ 4 → v ∈ T := fun v hv4 ↦ by
      fin_cases v
      · exact ⟨e₀₁, by simp [f₀], by simp [e₀₁]⟩
      · exact ⟨e₀₁, by simp [f₀], by simp [e₀₁]⟩
      · exact ⟨e₂₃, by simp [f₀], by simp [e₂₃]⟩
      · exact ⟨e₂₃, by simp [f₀], by simp [e₂₃]⟩
      · exact absurd rfl hv4
    ext x y
    simp only [deleteVertices_adj, bot_adj, iff_false]
    intro hadj
    have h4 : ∀ z : {v : Fin 5 // v ∉ T}, z.1 = 4 := fun ⟨v, hv⟩ ↦
      by_contra fun hv4 ↦ hv (hmemT v hv4)
    rw [h4 x, h4 y] at hadj
    exact wheelFourGraph.loopless.irrefl 4 hadj
  · intro heq
    obtain ⟨g, hpg, hwt⟩ := exists_isPerfectMiddleRomanDom_weight_eq wheelFourGraph
    have hg : IsMinMiddleRomanDom wheelFourGraph g :=
      (isMinMiddleRomanDom_iff wheelFourGraph g).mpr ⟨hpg.isMiddleRomanDom, hwt.trans heq.symm⟩
    let Tg : Set (Fin 5) := {u : Fin 5 | ∃ e ∈ edgeLevel g 2, u ∈ (e : Sym2 (Fin 5))}
    have hbot : deleteVertices wheelFourGraph Tg = ⊥ :=
      claim6_deleteVertices_edgeLevel_two_eq_bot hpg hg
    have hE2 : ∃ e : wheelFourGraph.edgeSet, e ∈ edgeLevel g 2 := by
      by_contra! hnone
      have h0T : (0 : Fin 5) ∉ Tg := fun ⟨e, he, _⟩ ↦ hnone e he
      have h1T : (1 : Fin 5) ∉ Tg := fun ⟨e, he, _⟩ ↦ hnone e he
      have hadj : (deleteVertices wheelFourGraph Tg).Adj ⟨0, h0T⟩ ⟨1, h1T⟩ :=
        (deleteVertices_adj wheelFourGraph Tg _ _).mpr hadj01
      rw [hbot] at hadj; exact hadj
    obtain ⟨e, he⟩ := hE2
    have no_adj_V1 : ∀ {x y : Fin 5},
        x ∈ vertexLevel g 1 → y ∈ vertexLevel g 1 → wheelFourGraph.Adj x y → False := by
      intro x y hx1 hy1 hxy
      have hxT : x ∉ Tg := fun ⟨e', he', hxe'⟩ ↦ by
        have hx0 := claim3_mem_vertexLevel_zero_of_mem_edgeLevel_two hg he' hxe'
        rw [mem_vertexLevel_iff] at hx0 hx1; omega
      have hyT : y ∉ Tg := fun ⟨e', he', hye'⟩ ↦ by
        have hy0 := claim3_mem_vertexLevel_zero_of_mem_edgeLevel_two hg he' hye'
        rw [mem_vertexLevel_iff] at hy0 hy1; omega
      have hadj : (deleteVertices wheelFourGraph Tg).Adj ⟨x, hxT⟩ ⟨y, hyT⟩ :=
        (deleteVertices_adj wheelFourGraph Tg _ _).mpr hxy
      rw [hbot] at hadj; exact hadj
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    obtain ⟨hu, huw, hne1, hv, hvz, hne2, hwz⟩ :=
      wheelEdgeWitness_spec a b (wheelFourGraph.mem_edgeSet.mp hs)
    exact no_adj_V1
      (claim5_adj_mem_vertexLevel_one hpg hg he (Sym2.mem_iff.mpr hu) huw
        (fun h ↦ hne1 (Sym2.eq_iff.mp h)))
      (claim5_adj_mem_vertexLevel_one hpg hg he (Sym2.mem_iff.mpr hv) hvz
        (fun h ↦ hne2 (Sym2.eq_iff.mp h)))
      hwz

end Counterexamples

end Papers.arxiv_2106_01539
