module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, Joona Karjalainen,
   Lasse Leskelä, "Normal and stable approximation to subgraph counts in superpositions of
   Bernoulli random graphs", arXiv:2107.02683, https://arxiv.org/abs/2107.02683, DOI:
   https://doi.org/10.1017/jpr.2023.48. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02683.Polychromatic

import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Component-Partition Vertex Bound for 2-Connected Subgraphs

Color-class graphs `Z_q`, their connected component counts `ρ_q`, component-level vertex lower
bounds `2 ρ_q ≤ v_q` and `v_q - ρ_q ≤ b_q`, and the global vertex-component inequality
`v_F + ∑_q ρ_q ≤ ∑_q v_q` for `2`-vertex-connected subgraphs (`\eqref{2021-06-28+4}`).

All results are proved under standard Lean axioms.

## Main declarations

- `classGraph`, `classGraph_adj`, `classComponentCount`, `classComponentCount_def`,
  `classComponentCount_bounds`
- `card_verts_add_sum_componentCount_le_sum_classVertCount`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.02683`), Section 2.2
(`\eqref{2021-06-28+4}`).

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped BigOperators Finset

namespace Papers.arxiv_2107_02683

/-! ### 1. Color-Class Graphs and Component Bounds -/

section ClassGraphs

/-- Simple graph `Z_q` induced by an equivalence class `q` of `s : Setoid H.edgeSet` on the
vertices incident to edges in `q`. -/
@[expose]
def classGraph {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) :
    SimpleGraph {v : Fin n // ∃ e : H.edgeSet, Quotient.mk s e = q ∧ v ∈ e.1} where
  Adj u v := ∃ e : H.edgeSet, Quotient.mk s e = q ∧ s(u.1, v.1) = e.1
  symm := ⟨fun _ _ ⟨e, hq, he⟩ ↦ ⟨e, hq, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨e, _, he⟩ ↦ by
    have hnot : ¬ e.1.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet _ (H.edgeSet_subset e.2)
    exact hnot (he ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

theorem classGraph_adj {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s)
    (u v : {v : Fin n // ∃ e : H.edgeSet, Quotient.mk s e = q ∧ v ∈ e.1}) :
    (classGraph s q).Adj u v ↔
      ∃ e : H.edgeSet, Quotient.mk s e = q ∧ s(u.1, v.1) = e.1 :=
  Iff.rfl

/-- Number `ρ_q` of connected components of `classGraph s q`. -/
@[expose]
noncomputable def classComponentCount {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) : ℕ :=
  Nat.card (classGraph s q).ConnectedComponent

theorem classComponentCount_def {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) :
    classComponentCount s q = Nat.card (classGraph s q).ConnectedComponent :=
  rfl

private lemma walk_deleteEdges_singleton {V : Type*} {G : SimpleGraph V} {u v : V}
    {x y : V} (p : G.Walk x y) :
    (G.deleteEdges {s(u, v)}).Reachable x y ∨
      (((G.deleteEdges {s(u, v)}).Reachable x u ∨
        (G.deleteEdges {s(u, v)}).Reachable x v) ∧
       ((G.deleteEdges {s(u, v)}).Reachable u y ∨
        (G.deleteEdges {s(u, v)}).Reachable v y)) := by
  let G' := G.deleteEdges {s(u, v)}
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons a b c hab _ ih =>
    by_cases he : s(a, b) = s(u, v)
    · have ha : a = u ∨ a = v := Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_left a b)
      have hb : b = u ∨ b = v := Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_right a b)
      refine Or.inr ⟨?_, ?_⟩
      · rcases ha with rfl | rfl
        · exact Or.inl (SimpleGraph.Reachable.refl _)
        · exact Or.inr (SimpleGraph.Reachable.refl _)
      · rcases ih with hby | ⟨_, huy⟩
        · rcases hb with rfl | rfl
          · exact Or.inl hby
          · exact Or.inr hby
        · exact huy
    · have hadj : G'.Adj a b := ⟨hab, by simp [he]⟩
      have hreach : G'.Reachable a b := hadj.reachable
      rcases ih with hbc | ⟨hbu, huy⟩
      · exact Or.inl (hreach.trans hbc)
      · refine Or.inr ⟨?_, huy⟩
        rcases hbu with hbu | hbv
        · exact Or.inl (hreach.trans hbu)
        · exact Or.inr (hreach.trans hbv)

private lemma card_connectedComponent_deleteEdges_singleton_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (u v : V) :
    Nat.card (G.deleteEdges {s(u, v)}).ConnectedComponent ≤
      Nat.card G.ConnectedComponent + 1 := by
  classical
  let G' := G.deleteEdges {s(u, v)}
  let mapCC : G'.ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le {s(u, v)}))
  let φ : G'.ConnectedComponent → Option G.ConnectedComponent := fun c ↦
    if c = G'.connectedComponentMk u then none else some (mapCC c)
  have hφ : Function.Injective φ := fun c₁ c₂ h ↦ by
    dsimp only [φ] at h
    by_cases h1 : c₁ = G'.connectedComponentMk u <;>
      by_cases h2 : c₂ = G'.connectedComponentMk u
    · exact h1.trans h2.symm
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
      obtain ⟨x, rfl⟩ := c₁.exists_rep
      obtain ⟨y, rfl⟩ := c₂.exists_rep
      have hreach : G.Reachable x y := ConnectedComponent.exact h
      obtain ⟨p⟩ := hreach
      rcases walk_deleteEdges_singleton (u := u) (v := v) p with hxy | ⟨hxu, huy⟩
      · exact ConnectedComponent.sound hxy
      · have hxu' : ¬ G'.Reachable x u := fun hr ↦ h1 (ConnectedComponent.sound hr)
        have huy' : ¬ G'.Reachable u y := fun hr ↦ h2 (ConnectedComponent.sound hr.symm)
        have hxv : G'.Reachable x v := hxu.resolve_left hxu'
        have hvy : G'.Reachable v y := huy.resolve_left huy'
        exact ConnectedComponent.sound (hxv.trans hvy)
  have hle := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} G.ConnectedComponent), Nat.card_sum,
    Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at hle
  exact hle

private lemma card_le_card_connectedComponent_add_ncard_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    Fintype.card V ≤ Nat.card G.ConnectedComponent + G.edgeSet.ncard := by
  classical
  suffices h : ∀ k (G : SimpleGraph V), G.edgeSet.ncard = k →
      Fintype.card V ≤ Nat.card G.ConnectedComponent + k from
    h G.edgeSet.ncard G rfl
  intro k
  induction k with
  | zero =>
    intro G hk
    have hempty : G.edgeSet = ∅ := (Set.ncard_eq_zero (s := G.edgeSet)).mp hk
    have hinj : Function.Injective G.connectedComponentMk := fun x y h ↦ by
      obtain ⟨p⟩ := ConnectedComponent.exact h
      cases p with
      | nil => rfl
      | cons hab _ =>
        exfalso
        have hmem := G.mem_edgeSet.mpr hab
        rw [hempty] at hmem
        exact hmem
    simpa [Nat.card_eq_fintype_card] using
      Nat.card_le_card_of_injective G.connectedComponentMk hinj
  | succ k ih =>
    intro G hk
    have hne : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | _ u v =>
    let G' := G.deleteEdges {s(u, v)}
    have hcard' : G'.edgeSet.ncard = k := by
      have heq : G'.edgeSet = G.edgeSet \ {s(u, v)} := G.edgeSet_deleteEdges {s(u, v)}
      rw [heq, Set.ncard_sdiff_singleton_of_mem he, hk]
      omega
    have h1 := ih G' hcard'
    have h2 := card_connectedComponent_deleteEdges_singleton_le G u v
    dsimp only [G'] at h1
    omega

/-- In each color class `q`, `1 ≤ ρ_q`, `v_q - ρ_q ≤ b_q`, `2 ρ_q ≤ v_q`, and
`1 ≤ v_q - ρ_q`. -/
theorem classComponentCount_bounds {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) :
    1 ≤ classComponentCount s q ∧
      classVertCount s q - classComponentCount s q ≤ classEdgeCount s q ∧
      2 * classComponentCount s q ≤ classVertCount s q ∧
      1 ≤ classVertCount s q - classComponentCount s q := by
  classical
  let Vq := {v : Fin n // ∃ e : H.edgeSet, Quotient.mk s e = q ∧ v ∈ e.1}
  let G := classGraph s q
  obtain ⟨e₀, he₀⟩ := Quotient.exists_rep q
  obtain ⟨⟨u₀, _⟩, hu₀_eq⟩ := Sym2.mk_surjective e₀.1
  have hu₀ : u₀ ∈ e₀.1 := hu₀_eq ▸ Sym2.mem_mk_left _ _
  let v₀ : Vq := ⟨u₀, e₀, he₀, hu₀⟩
  have h1 : 1 ≤ classComponentCount s q := by
    rw [classComponentCount_def]
    exact Nat.card_pos_iff.mpr ⟨⟨G.connectedComponentMk v₀⟩, inferInstance⟩
  have hcardE : G.edgeSet.ncard = classEdgeCount s q := by
    rw [classEdgeCount_def, ← Nat.card_coe_set_eq]
    refine Nat.card_congr ?_
    let toVq (y : {e : H.edgeSet // Quotient.mk s e = q}) (v : Fin n) : Vq :=
      if hv : v ∈ y.1.1 then ⟨v, y.1, y.2, hv⟩ else v₀
    refine ⟨fun x ↦ ⟨⟨x.1.map Subtype.val, ?_⟩, ?_⟩,
      fun y ↦ ⟨y.1.1.map (toVq y), ?_⟩, ?_, ?_⟩
    · rcases x with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
      obtain ⟨e', _, he'⟩ := (classGraph_adj s q a b).mp he
      simp [he', e'.2]
    · rcases x with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
      obtain ⟨e', hq', he'⟩ := (classGraph_adj s q a b).mp he
      have hsub : (⟨s(a.1, b.1), he' ▸ e'.2⟩ : H.edgeSet) = e' := Subtype.ext he'
      rwa [← hsub] at hq'
    · rcases y with ⟨⟨e, heH⟩, hq⟩; induction e using Sym2.ind with | _ a b =>
      have ha : toVq ⟨⟨s(a, b), heH⟩, hq⟩ a =
          ⟨a, ⟨s(a, b), heH⟩, hq, Sym2.mem_mk_left a b⟩ := by
        simp [toVq]
      have hb : toVq ⟨⟨s(a, b), heH⟩, hq⟩ b =
          ⟨b, ⟨s(a, b), heH⟩, hq, Sym2.mem_mk_right a b⟩ := by
        simp [toVq]
      change G.Adj (toVq ⟨⟨s(a, b), heH⟩, hq⟩ a) (toVq ⟨⟨s(a, b), heH⟩, hq⟩ b)
      rw [ha, hb]
      exact ⟨⟨s(a, b), heH⟩, hq, rfl⟩
    · intro ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
      ext
      obtain ⟨e', hq', he'⟩ := (classGraph_adj s q a b).mp he
      have ha : toVq ⟨⟨s(a.1, b.1), he' ▸ e'.2⟩, by
          have hsub : (⟨s(a.1, b.1), he' ▸ e'.2⟩ : H.edgeSet) = e' := Subtype.ext he'
          rwa [← hsub] at hq'⟩ a.1 = a := by
        simp [toVq]
      have hb : toVq ⟨⟨s(a.1, b.1), he' ▸ e'.2⟩, by
          have hsub : (⟨s(a.1, b.1), he' ▸ e'.2⟩ : H.edgeSet) = e' := Subtype.ext he'
          rwa [← hsub] at hq'⟩ b.1 = b := by
        simp [toVq]
      simp [ha, hb]
    · intro ⟨⟨e, heH⟩, hq⟩; induction e using Sym2.ind with | _ a b =>
      ext
      have ha : (toVq ⟨⟨s(a, b), heH⟩, hq⟩ a).1 = a := by simp [toVq]
      have hb : (toVq ⟨⟨s(a, b), heH⟩, hq⟩ b).1 = b := by simp [toVq]
      simp [ha, hb]
  have hle := card_le_card_connectedComponent_add_ncard_edgeSet G
  rw [← Nat.card_eq_fintype_card, ← classVertCount_def s q,
    ← classComponentCount_def s q, hcardE] at hle
  have h2ρ : 2 * classComponentCount s q ≤ classVertCount s q := by
    let sizeOfComp (c : G.ConnectedComponent) : ℕ :=
      #(Finset.univ.filter fun v : Vq ↦ G.connectedComponentMk v = c)
    have hge2 : ∀ c : G.ConnectedComponent, 2 ≤ sizeOfComp c := fun c ↦ by
      obtain ⟨⟨v, e, hqe, hve⟩, rfl⟩ := c.exists_rep
      have hnd : ¬ e.1.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet _ (H.edgeSet_subset e.2)
      obtain ⟨⟨a, b⟩, hab_eq⟩ := Sym2.mk_surjective e.1
      change s(a, b) = e.1 at hab_eq
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hab_eq ▸ hnd)
      have ha_mem : a ∈ e.1 := hab_eq ▸ Sym2.mem_mk_left a b
      have hb_mem : b ∈ e.1 := hab_eq ▸ Sym2.mem_mk_right a b
      let va : Vq := ⟨a, e, hqe, ha_mem⟩
      let vb : Vq := ⟨b, e, hqe, hb_mem⟩
      have hadj : G.Adj va vb := ⟨e, hqe, hab_eq⟩
      have hcc_ab : G.connectedComponentMk va = G.connectedComponentMk vb :=
        ConnectedComponent.sound hadj.reachable
      have hcc_v : G.connectedComponentMk ⟨v, e, hqe, hve⟩ = G.connectedComponentMk va := by
        rcases Sym2.mem_iff.mp (hab_eq ▸ hve : v ∈ s(a, b)) with rfl | rfl
        · rfl
        · exact hcc_ab.symm
      have hne : va ≠ vb := fun h ↦ hab (congrArg Subtype.val h)
      have hsub : ({va, vb} : Finset Vq) ⊆ Finset.univ.filter fun w : Vq ↦
          G.connectedComponentMk w = G.connectedComponentMk ⟨v, e, hqe, hve⟩ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hw with rfl | rfl
        · exact hcc_v.symm
        · exact hcc_ab.symm.trans hcc_v.symm
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard
      exact hcard
    have hsum : ∑ c : G.ConnectedComponent, sizeOfComp c = Fintype.card Vq := by
      have h := Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ : Finset Vq) (Finset.univ : Finset G.ConnectedComponent)
        G.connectedComponentMk
      simpa [sizeOfComp] using h
    have hmul : 2 * Fintype.card G.ConnectedComponent ≤
        ∑ c : G.ConnectedComponent, sizeOfComp c := by
      calc 2 * Fintype.card G.ConnectedComponent
          = ∑ _c : G.ConnectedComponent, 2 := by simp [Finset.sum_const, mul_comm]
        _ ≤ ∑ c : G.ConnectedComponent, sizeOfComp c := Finset.sum_le_sum fun c _ ↦ hge2 c
    rw [hsum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hmul
    exact hmul
  exact ⟨h1, by omega, h2ρ, by omega⟩

end ClassGraphs

/-! ### 2. Connected Edge-Piece Assembly and Global Component Inequality -/

section PieceAssembly

/-- Connected edge piece `(V_c, E_c)` corresponding to a connected component of `Z_q`. -/
private structure EdgePiece (n : ℕ) where
  verts : Finset (Fin n)
  edges : Finset (Sym2 (Fin n))
  two_le : 2 ≤ #verts
  no_diag : ∀ e ∈ edges, ¬ e.IsDiag
  mem_verts : ∀ e ∈ edges, ∀ v ∈ e, v ∈ verts
  connected : ∀ x : verts, ∀ y : verts,
    ((SimpleGraph.fromEdgeSet (edges : Set (Sym2 (Fin n)))).induce
      (verts : Set (Fin n))).Reachable x y

/-- Induced graph on vertex set `V` with edge set `E`. -/
private def pieceGraph {n : ℕ} (V : Finset (Fin n)) (E : Finset (Sym2 (Fin n))) :
    SimpleGraph V :=
  (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).induce (V : Set (Fin n))

private lemma pieceGraph_adj_iff {n : ℕ} (V : Finset (Fin n)) (E : Finset (Sym2 (Fin n)))
    (x y : V) :
    (pieceGraph V E).Adj x y ↔ x ≠ y ∧ s(x.1, y.1) ∈ E := by
  rw [pieceGraph, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  exact ⟨fun ⟨he, hne⟩ ↦ ⟨fun h ↦ hne (congrArg Subtype.val h), he⟩,
    fun ⟨hne, he⟩ ↦ ⟨he, fun h ↦ hne (Subtype.ext h)⟩⟩

private lemma reachable_pieceGraph_mono {n : ℕ} {V₁ V₂ : Finset (Fin n)}
    {E₁ E₂ : Finset (Sym2 (Fin n))} (hV : V₁ ⊆ V₂) (hE : E₁ ⊆ E₂) {x y : V₁}
    (hr : (pieceGraph V₁ E₁).Reachable x y) :
    (pieceGraph V₂ E₂).Reachable ⟨x.1, hV x.2⟩ ⟨y.1, hV y.2⟩ := by
  obtain ⟨w⟩ := hr
  refine ⟨w.map (⟨fun v ↦ ⟨v.1, hV v.2⟩, fun {a b} hab ↦ ?_⟩ :
    pieceGraph V₁ E₁ →g pieceGraph V₂ E₂)⟩
  rw [pieceGraph_adj_iff] at hab ⊢
  exact ⟨fun heq ↦ hab.1 (Subtype.ext (congrArg (fun z : V₂ ↦ z.1) heq)), hE hab.2⟩

private lemma walk_pieceGraph_stay_in_comp {n : ℕ} (V : Finset (Fin n))
    (E : Finset (Sym2 (Fin n))) (p : EdgePiece n)
    (hE_mem : ∀ e ∈ E, ∀ v ∈ e, v ∈ V)
    (c₀ : (pieceGraph V E).ConnectedComponent)
    (hdisj : ∀ v : V, (pieceGraph V E).connectedComponentMk v = c₀ → v.1 ∉ p.verts)
    {x : (V ∪ p.verts : Finset (Fin n))}
    (hxV : ∃ hx : x.1 ∈ V, (pieceGraph V E).connectedComponentMk ⟨x.1, hx⟩ = c₀)
    {y : (V ∪ p.verts : Finset (Fin n))}
    (w : (pieceGraph (V ∪ p.verts) (E ∪ p.edges)).Walk x y) :
    ∃ hy : y.1 ∈ V, (pieceGraph V E).connectedComponentMk ⟨y.1, hy⟩ = c₀ := by
  induction w with
  | nil => exact hxV
  | @cons a b c hab _ ih =>
    apply ih
    obtain ⟨haV, ha_cc⟩ := hxV
    rw [pieceGraph_adj_iff] at hab
    have he : s(a.1, b.1) ∈ E := by
      rcases Finset.mem_union.mp hab.2 with hE' | hp'
      · exact hE'
      · exfalso
        exact hdisj ⟨a.1, haV⟩ ha_cc
          (p.mem_verts s(a.1, b.1) hp' a.1 (Sym2.mem_mk_left _ _))
    have hbV : b.1 ∈ V := hE_mem s(a.1, b.1) he b.1 (Sym2.mem_mk_right _ _)
    have hadj : (pieceGraph V E).Adj ⟨a.1, haV⟩ ⟨b.1, hbV⟩ :=
      (pieceGraph_adj_iff V E _ _).mpr
        ⟨fun h ↦ hab.1 (Subtype.ext (congrArg (fun z : V ↦ z.1) h)), he⟩
    exact ⟨hbV, ha_cc.symm ▸ (ConnectedComponent.sound hadj.reachable).symm⟩

private lemma walk_pieceGraph_merge_or_stay {n : ℕ} (V : Finset (Fin n))
    (E : Finset (Sym2 (Fin n))) (p : EdgePiece n)
    (hE_mem : ∀ e ∈ E, ∀ v ∈ e, v ∈ V)
    (S : Finset (pieceGraph V E).ConnectedComponent)
    (hS : ∀ c, c ∈ S ↔ ∃ v : V, (pieceGraph V E).connectedComponentMk v = c ∧ v.1 ∈ p.verts)
    {x y : (V ∪ p.verts : Finset (Fin n))}
    (hx_not : ∀ hx : x.1 ∈ V, (pieceGraph V E).connectedComponentMk ⟨x.1, hx⟩ ∉ S)
    (hx_not_p : x.1 ∉ p.verts)
    (w : (pieceGraph (V ∪ p.verts) (E ∪ p.edges)).Walk x y) :
    ∃ (hx : x.1 ∈ V) (hy : y.1 ∈ V),
      (pieceGraph V E).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  have hxV : x.1 ∈ V := (Finset.mem_union.mp x.2).resolve_right hx_not_p
  let c₀ := (pieceGraph V E).connectedComponentMk ⟨x.1, hxV⟩
  have hdisj : ∀ v : V, (pieceGraph V E).connectedComponentMk v = c₀ → v.1 ∉ p.verts := by
    intro v hv hvp
    exact hx_not hxV ((hS c₀).mpr ⟨v, hv, hvp⟩)
  obtain ⟨hyV, hy_cc⟩ := walk_pieceGraph_stay_in_comp V E p hE_mem c₀ hdisj ⟨hxV, rfl⟩ w
  exact ⟨hxV, hyV, ConnectedComponent.exact hy_cc.symm⟩

private lemma step_union_piece_verts_components {n : ℕ} (V : Finset (Fin n))
    (E : Finset (Sym2 (Fin n))) (p : EdgePiece n)
    (hE_mem : ∀ e ∈ E, ∀ v ∈ e, v ∈ V)
    (hV_ge2 : ∀ c : (pieceGraph V E).ConnectedComponent,
      2 ≤ Nat.card {v : V // (pieceGraph V E).connectedComponentMk v = c}) :
    (∀ c : (pieceGraph (V ∪ p.verts) (E ∪ p.edges)).ConnectedComponent,
      2 ≤ Nat.card {v : (V ∪ p.verts : Finset (Fin n)) //
        (pieceGraph (V ∪ p.verts) (E ∪ p.edges)).connectedComponentMk v = c}) ∧
    (#(V ∪ p.verts) -
        Nat.card (pieceGraph (V ∪ p.verts) (E ∪ p.edges)).ConnectedComponent : ℤ) ≤
      (#V - Nat.card (pieceGraph V E).ConnectedComponent : ℤ) + ((#p.verts : ℤ) - 1) := by
  classical
  let V' := V ∪ p.verts
  let E' := E ∪ p.edges
  let G := pieceGraph V E
  let G' := pieceGraph V' E'
  let S : Finset G.ConnectedComponent := Finset.univ.filter fun c ↦
    ∃ v : V, G.connectedComponentMk v = c ∧ v.1 ∈ p.verts
  have hS_iff : ∀ c, c ∈ S ↔ ∃ v : V, G.connectedComponentMk v = c ∧ v.1 ∈ p.verts := by
    intro c; simp [S]
  have hV_ge2_fin : ∀ c : G.ConnectedComponent,
      2 ≤ #(Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = c) := fun c ↦ by
    have hc := hV_ge2 c
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  have hcomp_ge2 : ∀ c' : G'.ConnectedComponent,
      2 ≤ #(Finset.univ.filter fun v : V' ↦ G'.connectedComponentMk v = c') := by
    intro c'
    obtain ⟨x, rfl⟩ := c'.exists_rep
    let embP : p.verts ↪ V' := ⟨fun v ↦ ⟨v.1, Finset.mem_union_right V v.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : V' ↦ z.1) h)⟩
    let embV : V ↪ V' := ⟨fun v ↦ ⟨v.1, Finset.mem_union_left p.verts v.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : V' ↦ z.1) h)⟩
    by_cases hxp : x.1 ∈ p.verts ∨ (∃ hx : x.1 ∈ V, G.connectedComponentMk ⟨x.1, hx⟩ ∈ S)
    · have hsub : p.verts.attach.map embP ⊆
          Finset.univ.filter fun v : V' ↦
            G'.connectedComponentMk v = G'.connectedComponentMk x := by
        intro w hw
        simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_filter, Finset.mem_univ] at hw ⊢
        obtain ⟨u, hu, rfl⟩ := hw
        apply ConnectedComponent.sound
        rcases hxp with hx_p | ⟨hxV, hxS⟩
        · exact reachable_pieceGraph_mono Finset.subset_union_right Finset.subset_union_right
            (p.connected ⟨u, hu⟩ ⟨x.1, hx_p⟩)
        · obtain ⟨v, hv_cc, hv_p⟩ := (hS_iff _).mp hxS
          have h1 : G'.Reachable (embP ⟨u, hu⟩) (embV v) :=
            reachable_pieceGraph_mono Finset.subset_union_right Finset.subset_union_right
              (p.connected ⟨u, hu⟩ ⟨v.1, hv_p⟩)
          have h2 : G'.Reachable (embV v) x := by
            have hmono : G'.Reachable (embV v) ⟨x.1, Finset.mem_union_left p.verts hxV⟩ :=
              reachable_pieceGraph_mono (Finset.subset_union_left (s₂ := p.verts))
                (Finset.subset_union_left (s₂ := p.edges)) (ConnectedComponent.exact hv_cc)
            exact hmono
          exact h1.trans h2
      have hcard_p : #(p.verts.attach.map embP) = #p.verts := by
        rw [Finset.card_map, Finset.card_attach]
      exact (p.two_le.trans_eq hcard_p.symm).trans (Finset.card_le_card hsub)
    · push Not at hxp
      have hxV : x.1 ∈ V := (Finset.mem_union.mp x.2).resolve_right hxp.1
      let c := G.connectedComponentMk ⟨x.1, hxV⟩
      have hsub : ((Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = c).map embV) ⊆
          Finset.univ.filter fun v : V' ↦
            G'.connectedComponentMk v = G'.connectedComponentMk x := by
        intro w hw
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Subtype.exists] at hw ⊢
        obtain ⟨u, hu, hu_cc, rfl⟩ := hw
        exact ConnectedComponent.sound (reachable_pieceGraph_mono Finset.subset_union_left
          Finset.subset_union_left (ConnectedComponent.exact hu_cc))
      have hcard_c := Finset.card_map embV
        (s := Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = c)
      exact ((hV_ge2_fin c).trans_eq hcard_c.symm).trans (Finset.card_le_card hsub)
  have hcomp_ge2_card : ∀ c' : G'.ConnectedComponent,
      2 ≤ Nat.card {v : V' // G'.connectedComponentMk v = c'} := fun c' ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hcomp_ge2 c'
  refine ⟨hcomp_ge2_card, ?_⟩
  have htwo := p.two_le
  by_cases hS_empty : S = ∅
  · have hdisj : Disjoint V p.verts := Finset.disjoint_left.mpr fun v hvV hvp ↦ by
      have hmem : G.connectedComponentMk ⟨v, hvV⟩ ∈ S := (hS_iff _).mpr ⟨⟨v, hvV⟩, rfl, hvp⟩
      simp [hS_empty] at hmem
    have hV_card : #V' = #V + #p.verts := Finset.card_union_of_disjoint hdisj
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #p.verts)
    let φ : G'.ConnectedComponent → G.ConnectedComponent ⊕ Unit :=
      ConnectedComponent.lift
        (fun x ↦ if hx : x.1 ∈ V then Sum.inl (G.connectedComponentMk ⟨x.1, hx⟩)
          else Sum.inr ())
        (fun x y w _hp ↦ by
          by_cases hxV : x.1 ∈ V
          · have hnotS : ∀ hx : x.1 ∈ V, G.connectedComponentMk ⟨x.1, hx⟩ ∉ S := fun _ ↦ by
              simp [hS_empty]
            have hxp : x.1 ∉ p.verts := fun h ↦ (Finset.disjoint_left.mp hdisj) hxV h
            obtain ⟨hx', hy', hreach⟩ := walk_pieceGraph_merge_or_stay V E p hE_mem S hS_iff
              hnotS hxp w
            simp only [hx', hy', ↓reduceDIte, Sum.inl.injEq]
            exact ConnectedComponent.sound hreach
          · have hyV : y.1 ∉ V := fun hy' ↦ by
              have hnotS : ∀ hy : y.1 ∈ V, G.connectedComponentMk ⟨y.1, hy⟩ ∉ S := fun _ ↦ by
                simp [hS_empty]
              have hyp : y.1 ∉ p.verts := fun h ↦ (Finset.disjoint_left.mp hdisj) hy' h
              obtain ⟨_, hx', _⟩ := walk_pieceGraph_merge_or_stay V E p hE_mem S hS_iff
                hnotS hyp w.reverse
              exact hxV hx'
            simp [hxV, hyV])
    let ψ : G.ConnectedComponent ⊕ Unit → G'.ConnectedComponent
      | Sum.inl c => c.map ⟨fun v ↦ ⟨v.1, Finset.mem_union_left p.verts v.2⟩,
          fun {a b} hab ↦ by
            rw [pieceGraph_adj_iff] at hab ⊢
            exact ⟨fun h ↦ hab.1 (Subtype.ext (congrArg (fun z : V' ↦ z.1) h)),
              Finset.mem_union_left _ hab.2⟩⟩
      | Sum.inr () => G'.connectedComponentMk ⟨u₀, Finset.mem_union_right V hu₀⟩
    have heqv : G'.ConnectedComponent ≃ G.ConnectedComponent ⊕ Unit :=
      { toFun := φ, invFun := ψ
        left_inv := fun c' ↦ by
          obtain ⟨x, rfl⟩ := c'.exists_rep
          change ψ (φ (G'.connectedComponentMk x)) = G'.connectedComponentMk x
          dsimp only [φ]
          rw [ConnectedComponent.lift_mk]
          by_cases hx : x.1 ∈ V
          · rw [dite_eq_left hx]
            change G'.connectedComponentMk ⟨x.1, Finset.mem_union_left p.verts hx⟩ =
              G'.connectedComponentMk x
            rfl
          · have hxp : x.1 ∈ p.verts := (Finset.mem_union.mp x.2).resolve_left hx
            rw [dite_eq_right hx]
            exact ConnectedComponent.sound (reachable_pieceGraph_mono Finset.subset_union_right
              Finset.subset_union_right (p.connected ⟨u₀, hu₀⟩ ⟨x.1, hxp⟩))
        right_inv := fun s' ↦ by
          rcases s' with c | ⟨⟩
          · obtain ⟨v, rfl⟩ := c.exists_rep
            change φ (G'.connectedComponentMk ⟨v.1, Finset.mem_union_left p.verts v.2⟩) =
              Sum.inl (G.connectedComponentMk v)
            dsimp only [φ]
            rw [ConnectedComponent.lift_mk, dite_eq_left v.2]
          · have hnu : u₀ ∉ V := fun h ↦ Finset.disjoint_left.mp hdisj h hu₀
            dsimp only [ψ, φ]
            rw [ConnectedComponent.lift_mk, dite_eq_right hnu] }
    have hρ : Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent + 1 := by
      rw [Nat.card_congr heqv, Nat.card_sum, Nat.card_eq_fintype_card (α := Unit),
        Fintype.card_unit]
    dsimp only [V', E', G', G] at hV_card hρ
    omega
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    obtain ⟨c₀, hc₀⟩ := hS_ne
    obtain ⟨v₀, _, hv₀_p⟩ := (hS_iff c₀).mp hc₀
    let x₀ : V' := ⟨v₀.1, Finset.mem_union_left p.verts v₀.2⟩
    let Compl := {c : G.ConnectedComponent // c ∉ S}
    let φ : G'.ConnectedComponent → Option Compl :=
      ConnectedComponent.lift
        (fun x ↦ if hx : x.1 ∈ V then
          if hnot : G.connectedComponentMk ⟨x.1, hx⟩ ∉ S then
            some ⟨G.connectedComponentMk ⟨x.1, hx⟩, hnot⟩
          else none
        else none)
        (fun x y w _hp ↦ by
          by_cases hx : ∃ hxV : x.1 ∈ V, G.connectedComponentMk ⟨x.1, hxV⟩ ∉ S
          · obtain ⟨hxV, hnotx⟩ := hx
            have hxp : x.1 ∉ p.verts := fun hp ↦ hnotx ((hS_iff _).mpr ⟨⟨x.1, hxV⟩, rfl, hp⟩)
            obtain ⟨hx', hy', hreach⟩ := walk_pieceGraph_merge_or_stay V E p hE_mem S hS_iff
              (fun _ ↦ hnotx) hxp w
            have hcc : G.connectedComponentMk ⟨y.1, hy'⟩ =
                G.connectedComponentMk ⟨x.1, hx'⟩ :=
              ConnectedComponent.sound hreach.symm
            have hnoty : G.connectedComponentMk ⟨y.1, hy'⟩ ∉ S := hcc ▸ hnotx
            rw [dite_eq_left hx', dite_eq_left hnotx, dite_eq_left hy', dite_eq_left hnoty]
            exact congrArg some (Subtype.ext hcc.symm)
          · by_cases hy : ∃ hyV : y.1 ∈ V, G.connectedComponentMk ⟨y.1, hyV⟩ ∉ S
            · exfalso
              obtain ⟨hyV, hnoty⟩ := hy
              have hyp : y.1 ∉ p.verts := fun hp ↦ hnoty ((hS_iff _).mpr ⟨⟨y.1, hyV⟩, rfl, hp⟩)
              obtain ⟨hy', hx', hreach⟩ := walk_pieceGraph_merge_or_stay V E p hE_mem S hS_iff
                (fun _ ↦ hnoty) hyp w.reverse
              have hcc : G.connectedComponentMk ⟨x.1, hx'⟩ =
                  G.connectedComponentMk ⟨y.1, hy'⟩ :=
                ConnectedComponent.sound hreach.symm
              exact hx ⟨hx', hcc ▸ hnoty⟩
            · push Not at hx hy
              by_cases hxV : x.1 ∈ V <;> by_cases hyV : y.1 ∈ V
              · simp [hxV, hyV, hx hxV, hy hyV]
              · simp [hxV, hyV, hx hxV]
              · simp [hxV, hyV, hy hyV]
              · simp [hxV, hyV])
    let ψ : Option Compl → G'.ConnectedComponent
      | none => G'.connectedComponentMk x₀
      | some c => c.1.map ⟨fun v ↦ ⟨v.1, Finset.mem_union_left p.verts v.2⟩,
          fun {a b} hab ↦ by
            rw [pieceGraph_adj_iff] at hab ⊢
            exact ⟨fun h ↦ hab.1 (Subtype.ext (congrArg (fun z : V' ↦ z.1) h)),
              Finset.mem_union_left _ hab.2⟩⟩
    have hreach_x₀ : ∀ x : V', (∃ hx : x.1 ∈ V, G.connectedComponentMk ⟨x.1, hx⟩ ∈ S) ∨
        x.1 ∈ p.verts → G'.Reachable x x₀ := by
      intro x hx
      rcases hx with ⟨hxV, hxS⟩ | hxp
      · obtain ⟨v₁, hv₁_cc, hv₁_p⟩ := (hS_iff _).mp hxS
        have h1 : G'.Reachable x ⟨v₁.1, Finset.mem_union_left p.verts v₁.2⟩ :=
          reachable_pieceGraph_mono (Finset.subset_union_left (s₂ := p.verts))
            (Finset.subset_union_left (s₂ := p.edges)) (ConnectedComponent.exact hv₁_cc.symm)
        have h2 : G'.Reachable ⟨v₁.1, Finset.mem_union_left p.verts v₁.2⟩ x₀ :=
          reachable_pieceGraph_mono Finset.subset_union_right Finset.subset_union_right
            (p.connected ⟨v₁.1, hv₁_p⟩ ⟨v₀.1, hv₀_p⟩)
        exact h1.trans h2
      · exact reachable_pieceGraph_mono Finset.subset_union_right Finset.subset_union_right
          (p.connected ⟨x.1, hxp⟩ ⟨v₀.1, hv₀_p⟩)
    have heqv : G'.ConnectedComponent ≃ Option Compl :=
      { toFun := φ, invFun := ψ
        left_inv := fun c' ↦ by
          obtain ⟨x, rfl⟩ := c'.exists_rep
          change ψ (φ (G'.connectedComponentMk x)) = G'.connectedComponentMk x
          dsimp only [φ]
          rw [ConnectedComponent.lift_mk]
          by_cases hxV : x.1 ∈ V
          · by_cases hnot : G.connectedComponentMk ⟨x.1, hxV⟩ ∉ S
            · rw [dite_eq_left hxV, dite_eq_left hnot]
              change G'.connectedComponentMk ⟨x.1, Finset.mem_union_left p.verts hxV⟩ =
                G'.connectedComponentMk x
              rfl
            · rw [not_not] at hnot
              rw [dite_eq_left hxV, dite_eq_right (not_not.mpr hnot)]
              exact (ConnectedComponent.sound (hreach_x₀ x (Or.inl ⟨hxV, hnot⟩))).symm
          · have hxp : x.1 ∈ p.verts := (Finset.mem_union.mp x.2).resolve_left hxV
            rw [dite_eq_right hxV]
            exact (ConnectedComponent.sound (hreach_x₀ x (Or.inr hxp))).symm
        right_inv := fun o ↦ by
          rcases o with _ | ⟨c, hc⟩
          · dsimp only [ψ, φ]
            rw [ConnectedComponent.lift_mk, dite_eq_left v₀.2]
            have hS₀ : G.connectedComponentMk ⟨v₀.1, v₀.2⟩ ∈ S :=
              (hS_iff _).mpr ⟨v₀, rfl, hv₀_p⟩
            rw [dite_eq_right (not_not.mpr hS₀)]
          · obtain ⟨v, rfl⟩ := c.exists_rep
            change G.connectedComponentMk v ∉ S at hc
            change φ (G'.connectedComponentMk ⟨v.1, Finset.mem_union_left p.verts v.2⟩) =
              some ⟨G.connectedComponentMk v, hc⟩
            dsimp only [φ]
            rw [ConnectedComponent.lift_mk, dite_eq_left v.2, dite_eq_left hc] }
    have hρ : Nat.card G'.ConnectedComponent + #S = Nat.card G.ConnectedComponent + 1 := by
      rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset G.ConnectedComponent)) (· ∈ S)
      have h1 : (Finset.univ.filter fun c : G.ConnectedComponent ↦ c ∈ S).card = #S := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1] at hpart
      have hpart' : #S + #(Finset.univ.filter fun x : G.ConnectedComponent ↦ x ∉ S) =
          Fintype.card G.ConnectedComponent := by
        convert hpart using 2
        rw [Finset.card_univ]
      have hcardG : Nat.card G.ConnectedComponent = Fintype.card G.ConnectedComponent :=
        Nat.card_eq_fintype_card
      rw [hcardG, ← hpart']
      omega
    have hinter_ge : #S ≤ #(V ∩ p.verts) := by
      refine Finset.card_le_card_of_surjOn
        (fun x : Fin n ↦ if hx : x ∈ V then G.connectedComponentMk ⟨x, hx⟩ else
          G.connectedComponentMk v₀) ?_
      intro c hc
      obtain ⟨v, hv_cc, hv_p⟩ := (hS_iff c).mp hc
      exact ⟨v.1, Finset.mem_inter.mpr ⟨v.2, hv_p⟩, by simp [v.2, hv_cc]⟩
    have hU_card : #V' + #(V ∩ p.verts) = #V + #p.verts :=
      Finset.card_union_add_card_inter V p.verts
    dsimp only [V', E', G', G] at hU_card hρ
    omega

/-- Union of vertex sets of a list of edge pieces. -/
private def foldVerts {n : ℕ} (L : List (EdgePiece n)) : Finset (Fin n) :=
  L.foldr (fun p acc ↦ p.verts ∪ acc) ∅

/-- Union of edge sets of a list of edge pieces. -/
private def foldEdges {n : ℕ} (L : List (EdgePiece n)) : Finset (Sym2 (Fin n)) :=
  L.foldr (fun p acc ↦ p.edges ∪ acc) ∅

private lemma mem_foldVerts {n : ℕ} (L : List (EdgePiece n)) (v : Fin n) :
    v ∈ foldVerts L ↔ ∃ p ∈ L, v ∈ p.verts := by
  induction L with
  | nil => simp [foldVerts]
  | cons p L ih =>
    change v ∈ p.verts ∪ foldVerts L ↔ _
    rw [Finset.mem_union, ih]
    simp

private lemma mem_foldEdges {n : ℕ} (L : List (EdgePiece n)) (e : Sym2 (Fin n)) :
    e ∈ foldEdges L ↔ ∃ p ∈ L, e ∈ p.edges := by
  induction L with
  | nil => simp [foldEdges]
  | cons p L ih =>
    change e ∈ p.edges ∪ foldEdges L ↔ _
    rw [Finset.mem_union, ih]
    simp

private lemma foldVerts_append {n : ℕ} (L₁ L₂ : List (EdgePiece n)) :
    foldVerts (L₁ ++ L₂) = foldVerts L₁ ∪ foldVerts L₂ := by
  induction L₁ with
  | nil => simp [foldVerts]
  | cons p L ih =>
    change p.verts ∪ foldVerts (L ++ L₂) = (p.verts ∪ foldVerts L) ∪ foldVerts L₂
    rw [ih, Finset.union_assoc]

private lemma foldEdges_append {n : ℕ} (L₁ L₂ : List (EdgePiece n)) :
    foldEdges (L₁ ++ L₂) = foldEdges L₁ ∪ foldEdges L₂ := by
  induction L₁ with
  | nil => simp [foldEdges]
  | cons p L ih =>
    change p.edges ∪ foldEdges (L ++ L₂) = (p.edges ∪ foldEdges L) ∪ foldEdges L₂
    rw [ih, Finset.union_assoc]

private lemma fold_closed {n : ℕ} (L : List (EdgePiece n)) :
    ∀ e ∈ foldEdges L, ∀ v ∈ e, v ∈ foldVerts L := by
  intro e he v hv
  obtain ⟨p, hp, hpe⟩ := (mem_foldEdges L e).mp he
  exact (mem_foldVerts L v).mpr ⟨p, hp, p.mem_verts e hpe v hv⟩

private lemma list_piece_inductive_bound {n : ℕ} (L : List (EdgePiece n)) (hL : L ≠ []) :
    (∀ c : (pieceGraph (foldVerts L) (foldEdges L)).ConnectedComponent,
      2 ≤ Nat.card {v : foldVerts L //
        (pieceGraph (foldVerts L) (foldEdges L)).connectedComponentMk v = c}) ∧
    1 ≤ Nat.card (pieceGraph (foldVerts L) (foldEdges L)).ConnectedComponent ∧
    (#(foldVerts L) - Nat.card (pieceGraph (foldVerts L) (foldEdges L)).ConnectedComponent : ℤ) ≤
      ((L.map (fun p ↦ #p.verts)).sum : ℤ) - (L.length : ℤ) := by
  classical
  induction L with
  | nil => exact absurd rfl hL
  | cons p L ih =>
    have htwo := p.two_le
    cases L with
    | nil =>
      have hV : foldVerts [p] = p.verts := by simp [foldVerts]
      have hE : foldEdges [p] = p.edges := by simp [foldEdges]
      rw [hV, hE]
      have h1 : ∀ c : (pieceGraph p.verts p.edges).ConnectedComponent,
          ∀ v : p.verts, (pieceGraph p.verts p.edges).connectedComponentMk v = c := fun c v ↦ by
        obtain ⟨u, rfl⟩ := c.exists_rep
        exact ConnectedComponent.sound (p.connected v u)
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #p.verts)
      have hcc_unique : Nat.card (pieceGraph p.verts p.edges).ConnectedComponent = 1 :=
        Nat.card_eq_one_iff_unique.mpr
          ⟨⟨fun c₁ c₂ ↦ (h1 c₁ ⟨u₀, hu₀⟩).symm.trans (h1 c₂ ⟨u₀, hu₀⟩)⟩,
            ⟨(pieceGraph p.verts p.edges).connectedComponentMk ⟨u₀, hu₀⟩⟩⟩
      refine ⟨fun c ↦ ?_, by omega, ?_⟩
      · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun v : p.verts ↦
            (pieceGraph p.verts p.edges).connectedComponentMk v = c) = Finset.univ := by
          ext v; simp [h1 c v]
        rw [hfilt, Finset.card_univ, Fintype.card_coe]
        exact htwo
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.length_cons, List.length_nil, zero_add, Nat.cast_one]
        rw [hcc_unique]
        omega
    | cons p' L' =>
      obtain ⟨hge2, h1, hbound⟩ := ih (List.cons_ne_nil p' L')
      have hstep := step_union_piece_verts_components (foldVerts (p' :: L'))
        (foldEdges (p' :: L')) p (fold_closed (p' :: L')) hge2
      have hV_eq : foldVerts (p :: p' :: L') = foldVerts (p' :: L') ∪ p.verts := by
        simp [foldVerts, Finset.union_comm]
      have hE_eq : foldEdges (p :: p' :: L') = foldEdges (p' :: L') ∪ p.edges := by
        simp [foldEdges, Finset.union_comm]
      rw [hV_eq, hE_eq]
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #p.verts)
      have h1' : 1 ≤ Nat.card (pieceGraph (foldVerts (p' :: L') ∪ p.verts)
          (foldEdges (p' :: L') ∪ p.edges)).ConnectedComponent :=
        Nat.card_pos_iff.mpr ⟨⟨(pieceGraph _ _).connectedComponentMk
          ⟨u₀, Finset.mem_union_right _ hu₀⟩⟩, inferInstance⟩
      refine ⟨hstep.1, h1', ?_⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one] at hbound ⊢
      have hstep2 := hstep.2
      omega

private lemma isConnected_coe_of_isTwoConnected {n : ℕ}
    {H : (⊤ : SimpleGraph (Fin n)).Subgraph} (hH : H.coe.IsVertexConnected 2) :
    ∀ u v : H.verts, ∀ w : Fin n, u.1 ≠ w → v.1 ≠ w →
      ∃ p : H.coe.Walk u v, ∀ z ∈ p.support, z.1 ≠ w := by
  intro u v w huw hvw
  by_cases hw : w ∈ H.verts
  · have hwalk := SimpleGraph.isVertexReachable_iff_exists_walk.mp
      (hH.isVertexReachable u v) (s := {⟨w, hw⟩}) (by simp)
      (fun h ↦ huw (congrArg Subtype.val h)) (fun h ↦ hvw (congrArg Subtype.val h))
    obtain ⟨p, hp⟩ := hwalk
    exact ⟨p, fun z hz hzw ↦ hp z hz (Subtype.ext hzw)⟩
  · obtain ⟨p⟩ := hH.connected (by decide : (2 : ℕ∞) ≠ 0) u v
    exact ⟨p, fun z _ hzw ↦ hw (hzw ▸ z.2)⟩

private lemma walk_stay_in_Cfin {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    {V₀ : Finset (Fin n)} {E₀ : Finset (Sym2 (Fin n))}
    (hE₀_mem : ∀ e ∈ E₀, ∀ v ∈ e, v ∈ V₀)
    (p_last : EdgePiece n) (hcoverE : ∀ e ∈ H.edgeSet, e ∈ E₀ ∪ p_last.edges)
    (c : (pieceGraph V₀ E₀).ConnectedComponent)
    (Cfin : Finset (Fin n))
    (hCfin : ∀ x : Fin n, x ∈ Cfin ↔
      ∃ hx : x ∈ V₀, (pieceGraph V₀ E₀).connectedComponentMk ⟨x, hx⟩ = c)
    (w : Fin n) (hwc : ∀ v ∈ Cfin, v ∈ p_last.verts → v = w)
    {a b : H.verts} (pw : H.coe.Walk a b)
    (ha : a.1 ∈ Cfin) (hpw : ∀ z ∈ pw.support, z.1 ≠ w) :
    b.1 ∈ Cfin := by
  induction pw with
  | nil => exact ha
  | @cons a b' d hab q ih =>
    apply ih
    · obtain ⟨haV, ha_cc⟩ := (hCfin a.1).mp ha
      have heH : s(a.1, b'.1) ∈ H.edgeSet := hab
      have he_not_p : s(a.1, b'.1) ∉ p_last.edges := fun hp ↦ by
        have hap : a.1 ∈ p_last.verts :=
          p_last.mem_verts s(a.1, b'.1) hp a.1 (Sym2.mem_mk_left _ _)
        exact hpw a (Walk.start_mem_support _) (hwc a.1 ha hap)
      have he₀ : s(a.1, b'.1) ∈ E₀ :=
        (Finset.mem_union.mp (hcoverE s(a.1, b'.1) heH)).resolve_right he_not_p
      have hb'V : b'.1 ∈ V₀ := hE₀_mem s(a.1, b'.1) he₀ b'.1 (Sym2.mem_mk_right _ _)
      have hadj : (pieceGraph V₀ E₀).Adj ⟨a.1, haV⟩ ⟨b'.1, hb'V⟩ :=
        (pieceGraph_adj_iff V₀ E₀ _ _).mpr
          ⟨fun heq ↦ hab.ne (Subtype.ext (congrArg (fun z : V₀ ↦ z.1) heq)), he₀⟩
      refine (hCfin b'.1).mpr ⟨hb'V, ?_⟩
      exact (ConnectedComponent.sound hadj.reachable).symm.trans ha_cc
    · intro z hz
      exact hpw z (Walk.support_cons hab q ▸ List.mem_cons_of_mem _ hz)

/-- Vertex set of the edge piece attached to a connected component `c` of `classGraph s q`. -/
private noncomputable def componentPieceVerts {n : ℕ}
    {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) (c : (classGraph s q).ConnectedComponent) :
    Finset (Fin n) :=
  @Finset.filter _ (fun v : Fin n ↦
    ∃ hv : ∃ e : H.edgeSet, Quotient.mk s e = q ∧ v ∈ e.1,
      (classGraph s q).connectedComponentMk ⟨v, hv⟩ = c)
    (Classical.decPred _) Finset.univ

private lemma mem_componentPieceVerts {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) (c : (classGraph s q).ConnectedComponent)
    (v : Fin n) :
    v ∈ componentPieceVerts s q c ↔
      ∃ hv : ∃ e : H.edgeSet, Quotient.mk s e = q ∧ v ∈ e.1,
        (classGraph s q).connectedComponentMk ⟨v, hv⟩ = c := by
  simp [componentPieceVerts]

/-- Edge set of the edge piece attached to a connected component `c` of `classGraph s q`. -/
private noncomputable def componentPieceEdges {n : ℕ}
    {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) (c : (classGraph s q).ConnectedComponent) :
    Finset (Sym2 (Fin n)) :=
  @Finset.filter _ (fun e : Sym2 (Fin n) ↦
    ∃ he : e ∈ H.edgeSet, Quotient.mk s ⟨e, he⟩ = q ∧
      ∀ v ∈ e, v ∈ componentPieceVerts s q c)
    (Classical.decPred _) Finset.univ

private lemma mem_componentPieceEdges {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) (c : (classGraph s q).ConnectedComponent)
    (e : Sym2 (Fin n)) :
    e ∈ componentPieceEdges s q c ↔
      ∃ he : e ∈ H.edgeSet, Quotient.mk s ⟨e, he⟩ = q ∧
        ∀ v ∈ e, v ∈ componentPieceVerts s q c := by
  simp [componentPieceEdges]

/-- Edge piece corresponding to a connected component `c` of `classGraph s q`. -/
private noncomputable def componentPiece {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) (q : Quotient s) (c : (classGraph s q).ConnectedComponent) :
    EdgePiece n where
  verts := componentPieceVerts s q c
  edges := componentPieceEdges s q c
  two_le := by
    classical
    obtain ⟨⟨v, e, hqe, hve⟩, rfl⟩ := c.exists_rep
    have hnd : ¬ e.1.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeSet _ (H.edgeSet_subset e.2)
    obtain ⟨⟨a, b⟩, hab_eq⟩ := Sym2.mk_surjective e.1
    change s(a, b) = e.1 at hab_eq
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hab_eq ▸ hnd)
    have ha_mem : a ∈ e.1 := hab_eq ▸ Sym2.mem_mk_left a b
    have hb_mem : b ∈ e.1 := hab_eq ▸ Sym2.mem_mk_right a b
    have hadj : (classGraph s q).Adj ⟨a, e, hqe, ha_mem⟩ ⟨b, e, hqe, hb_mem⟩ :=
      ⟨e, hqe, hab_eq⟩
    have hcc_ab : (classGraph s q).connectedComponentMk ⟨a, e, hqe, ha_mem⟩ =
        (classGraph s q).connectedComponentMk ⟨b, e, hqe, hb_mem⟩ :=
      ConnectedComponent.sound hadj.reachable
    have hcc_v : (classGraph s q).connectedComponentMk ⟨v, e, hqe, hve⟩ =
        (classGraph s q).connectedComponentMk ⟨a, e, hqe, ha_mem⟩ := by
      rcases Sym2.mem_iff.mp (hab_eq ▸ hve : v ∈ s(a, b)) with rfl | rfl
      · rfl
      · exact hcc_ab.symm
    have ha_in : a ∈ componentPieceVerts s q _ :=
      (mem_componentPieceVerts s q _ a).mpr ⟨⟨e, hqe, ha_mem⟩, hcc_v.symm⟩
    have hb_in : b ∈ componentPieceVerts s q _ :=
      (mem_componentPieceVerts s q _ b).mpr ⟨⟨e, hqe, hb_mem⟩, hcc_ab.symm.trans hcc_v.symm⟩
    have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨ha_in,
      Finset.singleton_subset_iff.mpr hb_in⟩)
    rw [Finset.card_pair hab] at hcard
    exact hcard
  no_diag := fun e he ↦ by
    obtain ⟨heH, _, _⟩ := (mem_componentPieceEdges s q c e).mp he
    exact SimpleGraph.not_isDiag_of_mem_edgeSet _ (H.edgeSet_subset heH)
  mem_verts := fun e he v hv ↦ ((mem_componentPieceEdges s q c e).mp he).2.2 v hv
  connected := fun x y ↦ by
    obtain ⟨_, hx_cc⟩ := (mem_componentPieceVerts s q c x.1).mp x.2
    obtain ⟨_, hy_cc⟩ := (mem_componentPieceVerts s q c y.1).mp y.2
    obtain ⟨w⟩ := ConnectedComponent.exact (hx_cc.trans hy_cc.symm)
    have hwalk : ∀ {a b : {v : Fin n // ∃ e : H.edgeSet, Quotient.mk s e = q ∧ v ∈ e.1}},
        (classGraph s q).Walk a b →
        (haV : a.1 ∈ componentPieceVerts s q c) →
        (hbV : b.1 ∈ componentPieceVerts s q c) →
        (pieceGraph (componentPieceVerts s q c) (componentPieceEdges s q c)).Reachable
          ⟨a.1, haV⟩ ⟨b.1, hbV⟩ := by
      intro a b w' haV hbV
      induction w' with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v z huv _ ih =>
        have hv_cc : (classGraph s q).connectedComponentMk v = c :=
          (ConnectedComponent.sound huv.reachable).symm.trans
            ((mem_componentPieceVerts s q c u.1).mp haV).2
        have hvV : v.1 ∈ componentPieceVerts s q c :=
          (mem_componentPieceVerts s q c v.1).mpr ⟨v.2, hv_cc⟩
        obtain ⟨e', hqe', he'⟩ := (classGraph_adj s q u v).mp huv
        have he_in : s(u.1, v.1) ∈ componentPieceEdges s q c :=
          (mem_componentPieceEdges s q c s(u.1, v.1)).mpr
            ⟨he'.symm ▸ e'.2, by
              have hsub : (⟨s(u.1, v.1), he'.symm ▸ e'.2⟩ : H.edgeSet) = e' := Subtype.ext he'
              rw [hsub]; exact hqe',
              fun w' hw' ↦ by
                rcases Sym2.mem_iff.mp hw' with rfl | rfl
                · exact haV
                · exact hvV⟩
        have hadj' : (pieceGraph (componentPieceVerts s q c)
            (componentPieceEdges s q c)).Adj ⟨u.1, haV⟩ ⟨v.1, hvV⟩ :=
          (pieceGraph_adj_iff _ _ _ _).mpr
            ⟨fun h ↦ huv.ne (Subtype.ext (congrArg (fun z : componentPieceVerts s q c ↦ z.1) h)),
              he_in⟩
        exact hadj'.reachable.trans (ih hvV hbV)
    exact hwalk w x.2 y.2

private lemma exists_edgePieces {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (s : Setoid H.edgeSet) :
    ∃ piecesList : List (EdgePiece n),
      piecesList.length = ∑ q ∈ quotientClasses s, classComponentCount s q ∧
      (piecesList.map (fun p ↦ #p.verts)).sum = ∑ q ∈ quotientClasses s, classVertCount s q ∧
      (∀ e ∈ H.edgeSet, e ∈ foldEdges piecesList) ∧
      (∀ v ∈ foldVerts piecesList, v ∈ H.verts) := by
  classical
  let piecesList : List (EdgePiece n) :=
    (quotientClasses s).toList.flatMap fun q ↦
      (@Finset.univ (classGraph s q).ConnectedComponent (Fintype.ofFinite _)).toList.map
        (componentPiece s q)
  refine ⟨piecesList, ?_, ?_, ?_, ?_⟩
  · simp only [piecesList, List.length_flatMap, List.length_map, Finset.length_toList]
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [classComponentCount_def,
      @Nat.card_eq_fintype_card (classGraph s q).ConnectedComponent (Fintype.ofFinite _),
      @Finset.card_univ (classGraph s q).ConnectedComponent (Fintype.ofFinite _)]
  · have hsum_flatMap : ∀ {α β : Type} (l : List α) (f : α → List β) (h : β → ℕ),
        ((l.flatMap f).map h).sum = (l.map fun x ↦ ((f x).map h).sum).sum := by
      intro α β l f h; induction l with
      | nil => simp
      | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    dsimp only [piecesList]
    refine (hsum_flatMap (quotientClasses s).toList
      (fun q ↦ (@Finset.univ (classGraph s q).ConnectedComponent
        (Fintype.ofFinite _)).toList.map (componentPiece s q))
      (fun p : EdgePiece n ↦ #p.verts)).trans ?_
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [List.map_map, Function.comp_def]
    rw [Finset.sum_map_toList]
    let Vq := {v : Fin n // ∃ e : H.edgeSet, Quotient.mk s e = q ∧ v ∈ e.1}
    let Gq := classGraph s q
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset Vq)
      (@Finset.univ Gq.ConnectedComponent (Fintype.ofFinite _)) Gq.connectedComponentMk
    have hterm : ∀ c : Gq.ConnectedComponent,
        #(componentPiece s q c).verts =
        #(Finset.univ.filter fun u : Vq ↦ Gq.connectedComponentMk u = c) := fun c ↦ by
      have himg : (Finset.univ.filter fun u : Vq ↦ Gq.connectedComponentMk u = c).image
          Subtype.val = componentPieceVerts s q c := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Subtype.exists, mem_componentPieceVerts]
        exact ⟨fun ⟨u, hu, hu_cc, huv⟩ ↦ ⟨huv ▸ hu, huv ▸ hu_cc⟩,
          fun ⟨hv, hv_cc⟩ ↦ ⟨v, hv, hv_cc, rfl⟩⟩
      change #(componentPieceVerts s q c) = _
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hsum_congr : ∑ c ∈ @Finset.univ Gq.ConnectedComponent (Fintype.ofFinite _),
        #(componentPiece s q c).verts =
        ∑ c ∈ @Finset.univ Gq.ConnectedComponent (Fintype.ofFinite _),
          #(Finset.univ.filter fun u : Vq ↦ Gq.connectedComponentMk u = c) :=
      Finset.sum_congr rfl fun c _ ↦ hterm c
    rw [hsum_congr, classVertCount_def, Nat.card_eq_fintype_card]
    refine hfib.trans ?_
    simp [Finset.mem_univ, Vq]
  · intro e heH
    rw [mem_foldEdges]
    let q := Quotient.mk s ⟨e, heH⟩
    let p₀ := (Sym2.mk_surjective e).choose
    have hp₀ : s(p₀.1, p₀.2) = e := (Sym2.mk_surjective e).choose_spec
    have hp₁ : p₀.1 ∈ e := hp₀ ▸ Sym2.mem_mk_left p₀.1 p₀.2
    let c := (classGraph s q).connectedComponentMk ⟨p₀.1, ⟨⟨e, heH⟩, rfl, hp₁⟩⟩
    refine ⟨componentPiece s q c, List.mem_flatMap.mpr ⟨q, Finset.mem_toList.mpr
      (by rw [quotientClasses_def]; exact @Finset.mem_univ _ (Fintype.ofFinite _) _),
      List.mem_map.mpr ⟨c, Finset.mem_toList.mpr
        (@Finset.mem_univ _ (Fintype.ofFinite _) c), rfl⟩⟩, ?_⟩
    change e ∈ componentPieceEdges s q c
    refine (mem_componentPieceEdges s q c e).mpr ⟨heH, rfl, fun v hv ↦ ?_⟩
    refine (mem_componentPieceVerts s q c v).mpr ⟨⟨⟨e, heH⟩, rfl, hv⟩, ?_⟩
    by_cases hva : v = p₀.1
    · subst hva; rfl
    · have hadj : (classGraph s q).Adj ⟨v, ⟨e, heH⟩, rfl, hv⟩
          ⟨p₀.1, ⟨e, heH⟩, rfl, hp₁⟩ := by
        refine ⟨⟨e, heH⟩, rfl, ?_⟩
        exact Sym2.eq_of_ne_mem hva (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) hv hp₁
      exact ConnectedComponent.sound hadj.reachable
  · intro v hv
    obtain ⟨p, hp, hvp⟩ := (mem_foldVerts piecesList v).mp hv
    simp only [piecesList, List.mem_flatMap, Finset.mem_toList, List.mem_map] at hp
    obtain ⟨q, _, c, _, rfl⟩ := hp
    obtain ⟨⟨e, heH⟩, _, hve⟩ := ((mem_componentPieceVerts s q c v).mp hvp).1
    exact H.mem_verts_of_mem_edge heH hve

/-- Combinatorial inequality `\eqref{2021-06-28+4}`: for a `2`-vertex-connected subgraph `H`
and nontrivial edge partition `s` (`r ≥ 2`),
`v_F + ∑_q ρ_q ≤ ∑_q v_q`. -/
theorem card_verts_add_sum_componentCount_le_sum_classVertCount {n : ℕ}
    {H : (⊤ : SimpleGraph (Fin n)).Subgraph} (hH : H.coe.IsVertexConnected 2)
    (s : Setoid H.edgeSet) (hs : s ∈ nontrivialEdgePartitions H.edgeSet) :
    Nat.card H.verts + ∑ q ∈ quotientClasses s, classComponentCount s q ≤
      ∑ q ∈ quotientClasses s, classVertCount s q := by
  classical
  have h2r : 2 ≤ Nat.card (Quotient s) := (mem_nontrivialEdgePartitions_iff s).mp hs
  obtain ⟨piecesList, hsum_len, hsum_verts, hfoldE, hfoldV⟩ := exists_edgePieces s
  have hlen : 2 ≤ piecesList.length := by
    have hge2 : 2 ≤ ∑ q ∈ quotientClasses s, classComponentCount s q := by
      calc 2 ≤ Nat.card (Quotient s) := h2r
        _ = #(quotientClasses s) := by
          rw [quotientClasses_def,
            @Nat.card_eq_fintype_card (Quotient s) (Fintype.ofFinite _),
            @Finset.card_univ (Quotient s) (Fintype.ofFinite _)]
        _ = ∑ _q ∈ quotientClasses s, 1 := by simp
        _ ≤ ∑ q ∈ quotientClasses s, classComponentCount s q :=
          Finset.sum_le_sum fun q _ ↦ (classComponentCount_bounds s q).1
    omega
  have hne : piecesList ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨L_init, p_last, hsplit⟩ :
      ∃ (L_init : List (EdgePiece n)) (p_last : EdgePiece n), piecesList = L_init ++ [p_last] :=
    ⟨piecesList.dropLast, piecesList.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hL_ne : L_init ≠ [] := by
    intro h0
    have hlen1 : piecesList.length = 1 := by
      rw [hsplit, h0, List.nil_append, List.length_singleton]
    omega
  obtain ⟨hge2_init, h1_init, hbound_init⟩ := list_piece_inductive_bound L_init hL_ne
  let V₀ := foldVerts L_init
  let E₀ := foldEdges L_init
  let G₀ := pieceGraph V₀ E₀
  have hcoverE : ∀ e ∈ H.edgeSet, e ∈ E₀ ∪ p_last.edges := fun e heH ↦ by
    have hmem : e ∈ foldEdges piecesList := hfoldE e heH
    rw [hsplit, foldEdges_append] at hmem
    change e ∈ E₀ ∪ foldEdges [p_last] at hmem
    simpa [foldEdges] using hmem
  have hcoverV : ∀ v : Fin n, v ∈ H.verts ↔ v ∈ V₀ ∪ p_last.verts := fun v ↦ by
    constructor
    · intro hv
      have hdeg : 2 ≤ H.coe.degree ⟨v, hv⟩ := by
        convert two_le_degree_of_isTwoConnected hH ⟨v, hv⟩
      obtain ⟨w, hw⟩ := (H.coe.degree_pos_iff_exists_adj ⟨v, hv⟩).mp (by omega)
      have heH : s(v, w.1) ∈ H.edgeSet := hw
      rcases Finset.mem_union.mp (hcoverE s(v, w.1) heH) with h0 | hl
      · exact Finset.mem_union_left _
          (fold_closed L_init s(v, w.1) h0 v (Sym2.mem_mk_left _ _))
      · exact Finset.mem_union_right _
          (p_last.mem_verts s(v, w.1) hl v (Sym2.mem_mk_left _ _))
    · intro hv
      apply hfoldV v
      rw [hsplit, foldVerts_append]
      change v ∈ V₀ ∪ foldVerts [p_last]
      simpa [foldVerts] using hv
  have hinter_each : ∀ c : G₀.ConnectedComponent,
      2 ≤ #(Finset.univ.filter fun v : V₀ ↦
        G₀.connectedComponentMk v = c ∧ v.1 ∈ p_last.verts) := by
    intro c
    by_contra hlt
    have hle1 : #(Finset.univ.filter fun v : V₀ ↦
        G₀.connectedComponentMk v = c ∧ v.1 ∈ p_last.verts) ≤ 1 := by omega
    let Cfin : Finset (Fin n) := (Finset.univ.filter fun v : V₀ ↦
      G₀.connectedComponentMk v = c).image Subtype.val
    have hCfin_iff : ∀ v : Fin n, v ∈ Cfin ↔
        ∃ hv : v ∈ V₀, G₀.connectedComponentMk ⟨v, hv⟩ = c := fun v ↦ by
      simp only [Cfin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists]
      exact ⟨fun ⟨u, huV, hu_cc, huv⟩ ↦ ⟨huv ▸ huV, huv ▸ hu_cc⟩,
        fun ⟨hvV, hv_cc⟩ ↦ ⟨v, hvV, hv_cc, rfl⟩⟩
    have hC_card : 2 ≤ #Cfin := by
      have hge2_c := hge2_init c
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hge2_c
      have hinj : Function.Injective (Subtype.val : V₀ → Fin n) := Subtype.val_injective
      rw [Finset.card_image_of_injective _ hinj]
      exact hge2_c
    obtain ⟨w, hwc⟩ : ∃ w : Fin n, ∀ v ∈ Cfin, v ∈ p_last.verts → v = w := by
      rcases Nat.eq_zero_or_pos #(Finset.univ.filter fun v : V₀ ↦
          G₀.connectedComponentMk v = c ∧ v.1 ∈ p_last.verts) with h0 | h1
      · obtain ⟨x₀, _⟩ := Finset.card_pos.mp (by omega : 0 < #Cfin)
        refine ⟨x₀, fun v hv hvp ↦ ?_⟩
        exfalso
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        have hempty := Finset.card_eq_zero.mp h0
        have hu_mem : u ∈ Finset.univ.filter fun v : V₀ ↦
            G₀.connectedComponentMk v = c ∧ v.1 ∈ p_last.verts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2, hvp⟩
        have hu_not : u ∉ Finset.univ.filter fun v : V₀ ↦
            G₀.connectedComponentMk v = c ∧ v.1 ∈ p_last.verts := by
          rw [hempty]; exact Finset.notMem_empty _
        exact hu_not hu_mem
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
        refine ⟨u.1, fun v hv hvp ↦ ?_⟩
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hv
        have hu'_mem : u' ∈ Finset.univ.filter fun v : V₀ ↦
            G₀.connectedComponentMk v = c ∧ v.1 ∈ p_last.verts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu').2, hvp⟩
        have heq := Finset.card_le_one.mp hle1 u' hu'_mem u hu
        exact congrArg Subtype.val heq
    have hp_last_two := p_last.two_le
    obtain ⟨x, hxC, hxw⟩ := Finset.exists_mem_ne (by omega : 1 < #Cfin) w
    obtain ⟨y, hyp, hyw⟩ := Finset.exists_mem_ne (by omega : 1 < #p_last.verts) w
    have hxV0 : x ∈ V₀ := by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxC
      exact u.2
    have hxH : x ∈ H.verts := (hcoverV x).mpr (Finset.mem_union_left _ hxV0)
    have hyH : y ∈ H.verts := (hcoverV y).mpr (Finset.mem_union_right _ hyp)
    obtain ⟨pw, hpw⟩ := isConnected_coe_of_isTwoConnected hH ⟨x, hxH⟩ ⟨y, hyH⟩ w hxw hyw
    have hyC : y ∈ Cfin := walk_stay_in_Cfin (fold_closed L_init) p_last hcoverE c Cfin
      hCfin_iff w hwc pw hxC hpw
    exact hyw (hwc y hyC hyp)
  have hinter_card : 2 * Nat.card G₀.ConnectedComponent ≤ #(V₀ ∩ p_last.verts) := by
    let S₀ : Finset V₀ := Finset.univ.filter fun v : V₀ ↦ v.1 ∈ p_last.verts
    have hsum_part : ∑ c : G₀.ConnectedComponent, #(Finset.univ.filter fun v : V₀ ↦
        G₀.connectedComponentMk v = c ∧ v.1 ∈ p_last.verts) = #S₀ := by
      have hcongr : ∀ c : G₀.ConnectedComponent,
          #(Finset.univ.filter fun v : V₀ ↦
            G₀.connectedComponentMk v = c ∧ v.1 ∈ p_last.verts) =
          #(S₀.filter fun v : V₀ ↦ G₀.connectedComponentMk v = c) := fun c ↦ by
        congr 1; ext v
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      rw [Finset.sum_congr rfl fun c _ ↦ hcongr c]
      have hfib := Finset.sum_card_fiberwise_eq_card_filter S₀
        (Finset.univ : Finset G₀.ConnectedComponent) G₀.connectedComponentMk
      simpa using hfib
    have hS₀_card : #S₀ = #(V₀ ∩ p_last.verts) := by
      have himg : S₀.image Subtype.val = V₀ ∩ p_last.verts := by
        ext x
        simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Subtype.exists, Finset.mem_inter]
        exact ⟨fun ⟨v, hv0, hvp, hvx⟩ ↦ ⟨hvx ▸ hv0, hvx ▸ hvp⟩,
          fun ⟨hx0, hxp⟩ ↦ ⟨x, hx0, hxp, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    calc 2 * Nat.card G₀.ConnectedComponent
        = 2 * Fintype.card G₀.ConnectedComponent := by rw [Nat.card_eq_fintype_card]
      _ = ∑ _c : G₀.ConnectedComponent, 2 := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ c : G₀.ConnectedComponent, #(Finset.univ.filter fun v : V₀ ↦
          G₀.connectedComponentMk v = c ∧ v.1 ∈ p_last.verts) :=
        Finset.sum_le_sum fun c _ ↦ hinter_each c
      _ = #S₀ := hsum_part
      _ = #(V₀ ∩ p_last.verts) := hS₀_card
  have hverts_eq : Nat.card H.verts = #(V₀ ∪ p_last.verts) := by
    have himg : (Finset.univ.filter fun v : Fin n ↦ v ∈ H.verts) = V₀ ∪ p_last.verts := by
      ext v; simp [hcoverV]
    rw [← himg, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hU_card : #(V₀ ∪ p_last.verts) + #(V₀ ∩ p_last.verts) = #V₀ + #p_last.verts :=
    Finset.card_union_add_card_inter V₀ p_last.verts
  have hmap_sum : (piecesList.map (fun p ↦ #p.verts)).sum =
      (L_init.map (fun p ↦ #p.verts)).sum + #p_last.verts := by
    rw [hsplit, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hlen_split : piecesList.length = L_init.length + 1 := by
    rw [hsplit, List.length_append, List.length_singleton]
  suffices hgoal : (#(V₀ ∪ p_last.verts) : ℤ) + (piecesList.length : ℤ) ≤
      ((piecesList.map (fun p ↦ #p.verts)).sum : ℤ) by
    rw [hverts_eq, ← hsum_len, ← hsum_verts]
    exact_mod_cast hgoal
  dsimp only [V₀, E₀, G₀] at hU_card hinter_card hbound_init h1_init ⊢
  have hU_z : (#(foldVerts L_init ∪ p_last.verts) : ℤ) +
      (#(foldVerts L_init ∩ p_last.verts) : ℤ) =
      (#(foldVerts L_init) : ℤ) + (#p_last.verts : ℤ) := by exact_mod_cast hU_card
  have hinter_z :
      2 * (Nat.card (pieceGraph (foldVerts L_init) (foldEdges L_init)).ConnectedComponent : ℤ) ≤
      (#(foldVerts L_init ∩ p_last.verts) : ℤ) := by exact_mod_cast hinter_card
  have h1_z :
      (1 : ℤ) ≤ Nat.card (pieceGraph (foldVerts L_init) (foldEdges L_init)).ConnectedComponent := by
    exact_mod_cast h1_init
  have hmap_z : ((piecesList.map (fun p ↦ #p.verts)).sum : ℤ) =
      ((L_init.map (fun p ↦ #p.verts)).sum : ℤ) + (#p_last.verts : ℤ) := by
    exact_mod_cast hmap_sum
  have hlen_z : (piecesList.length : ℤ) = (L_init.length : ℤ) + 1 := by
    exact_mod_cast hlen_split
  omega

end PieceAssembly

end Papers.arxiv_2107_02683
