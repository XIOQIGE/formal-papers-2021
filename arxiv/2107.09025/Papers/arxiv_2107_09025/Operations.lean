module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09025.Defs
public import Papers.arxiv_2107_09025.DegreeBounds
public import Papers.arxiv_2107_09025.CompleteGraphs
public import Papers.arxiv_2107_09025.BinaryOperations
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sum-Diameter Under Vertex and Edge Operations

Formalization of Section 11 (`\label{section: sd vertex edge addition deletion}`,
`main.tex:1393-1469`) of Rupert Li, *"The spum and sum-diameter of graphs: labelings of sum
graphs"* (`arXiv:2107.09025`).

## Main declarations

- `sumDiameter_induce_le` (`\label{proposition: sd induced subgraph}`, Proposition 11.2) and
  `sumDiameter_deleteVertex_le` (`\label{proposition: sd delete vertex}`, Proposition 11.1)
- `QuestionMonotonicityInducedSubgraph`, `questionMonotonicityInducedSubgraph_def`
  (`\label{question: monotonicity wrt induced subgraph}`, Question 11.3),
  `sumDiameter_eq_zero_of_subsingleton`, and `sumDiameter_induce_top_le` (`main.tex:1430`)
- `sumDiameter_deleteEdge_le` and `sumDiameter_contractEdge_le`
  (`\label{proposition: sd delete or contract edge}`, Proposition 11.4)
- `sumDiameter_addEdge_le` (`\label{proposition: sd add edge}`, Proposition 11.5)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

open Finset

/-! ### 1. Induced Subgraphs and Vertex Deletion (Propositions 11.1 & 11.2) -/

/-- For any finite nonempty simple graph `G` without isolated vertices and any vertex subset
`U : Set V`, the induced subgraph `G.induce U` satisfies
`sumDiameter (G.induce U) ≤ 2 * sumDiameter G - 2`. -/
theorem sumDiameter_induce_le {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) (U : Set V) :
    sumDiameter (G.induce U) ≤ 2 * sumDiameter G - 2 := by
  classical
  cases nonempty_fintype V
  obtain ⟨k', L', hp', ⟨e'⟩, hiso, hrng⟩ := exists_separated_sumLabeling_le hno
  let D : Finset ℤ := (univ.filter (fun v : V ↦ v ∉ U)).image (fun v ↦ (e' (.inl v)).1)
  let L_U : Finset ℤ := L' \ D
  let f : U → ℤ := fun u ↦ (e' (.inl u.1)).1
  have hf_inj : Function.Injective f := fun u₁ u₂ h ↦
    Subtype.ext (Sum.inl.inj (e'.injective (Subtype.ext h)))
  have hf_mem : ∀ u : U, f u ∈ L_U := fun u ↦ mem_sdiff.mpr ⟨(e' (.inl u.1)).2, fun hD ↦ by
    obtain ⟨w, hw, hwEq⟩ := mem_image.mp hD
    have hwu : w = u.1 := Sum.inl.inj (e'.injective (Subtype.ext hwEq))
    exact (mem_filter.mp hw).2 (hwu ▸ u.2)⟩
  have hadj : ∀ u₁ u₂ : U, u₁ ≠ u₂ → ((G.induce U).Adj u₁ u₂ ↔ f u₁ + f u₂ ∈ L_U) :=
    fun u₁ u₂ hne ↦ by
      change G.Adj u₁.1 u₂.1 ↔ f u₁ + f u₂ ∈ L_U
      rw [← addIsolated_adj_inl_inl (k := k'), ← e'.map_adj_iff, inducedSumGraph_adj]
      have hne_f : f u₁ ≠ f u₂ := hf_inj.ne hne
      refine ⟨fun ⟨_, hsumL'⟩ ↦ mem_sdiff.mpr ⟨hsumL', fun hD ↦ ?_⟩,
        fun hm ↦ ⟨hne_f, sdiff_subset hm⟩⟩
      obtain ⟨w, _, hwEq⟩ := mem_image.mp hD
      have hiso_sum := hiso (f u₁) (e' (.inl u₁.1)).2 (f u₂) (e' (.inl u₂.1)).2 hne_f hsumL'
      have hew : e' (.inl w) = ⟨f u₁ + f u₂, hsumL'⟩ := Subtype.ext hwEq
      refine hno w fun w' hadj_w ↦ hiso_sum (e' (.inl w')) ?_
      exact hew ▸ e'.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr hadj_w)
  have hiso_U : ∀ z ∈ L_U \ univ.image f, ∀ y ∈ L_U, z ≠ y → z + y ∉ L_U :=
    fun z hz y hy hne hsum ↦ by
      obtain ⟨hzLU, hzf⟩ := mem_sdiff.mp hz
      obtain ⟨hzL', hzD⟩ := mem_sdiff.mp hzLU
      obtain ⟨p, hp_eq⟩ := e'.toEquiv.surjective ⟨z, hzL'⟩
      rcases p with v | j
      · by_cases hvU : v ∈ U
        · exact hzf (mem_image.mpr ⟨⟨v, hvU⟩, mem_univ _, congrArg Subtype.val hp_eq⟩)
        · exact hzD (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hvU⟩,
            congrArg Subtype.val hp_eq⟩)
      · have hadjL' : (inducedSumGraph L').Adj ⟨z, hzL'⟩ ⟨y, sdiff_subset hy⟩ :=
          inducedSumGraph_adj.mpr ⟨hne, sdiff_subset hsum⟩
        obtain ⟨q, hq_eq⟩ := e'.toEquiv.surjective ⟨y, sdiff_subset hy⟩
        have hadj_p := e'.map_adj_iff.mp (hp_eq ▸ hq_eq ▸ hadjL')
        rcases q with w | i
        · exact addIsolated_adj_inr_inl hadj_p
        · exact addIsolated_adj_inr_inr hadj_p
  let eU := isoOfVertexMap (G.induce U) L_U f hf_inj hf_mem hadj hiso_U
  have hle_LU : sumDiameter (G.induce U) ≤ labelRange L_U :=
    sumDiameter_le_of_labeling ⟨fun z hz ↦ hp' z (sdiff_subset hz), _, ⟨eU⟩⟩
  by_cases hne_LU : L_U.Nonempty
  · exact hle_LU.trans ((labelRange_mono hne_LU sdiff_subset).trans hrng)
  · rw [not_nonempty_iff_eq_empty] at hne_LU
    rw [hne_LU, labelRange_empty] at hle_LU; omega

/-- Deleting a vertex `v` along with its incident edges from a finite simple graph `G` without
isolated vertices satisfies `sumDiameter (G.induce {w : V | w ≠ v}) ≤ 2 * sumDiameter G - 2`. -/
theorem sumDiameter_deleteVertex_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno : ∀ w : V, ¬ G.IsIsolated w) (v : V) :
    sumDiameter (G.induce {w : V | w ≠ v}) ≤ 2 * sumDiameter G - 2 := by
  have : Nonempty V := ⟨v⟩
  exact sumDiameter_induce_le hno {w : V | w ≠ v}

/-! ### 2. Open Question on Induced-Subgraph Monotonicity (Question 11.3) -/

/-- Open question asking whether `sumDiameter` is monotone under taking induced subgraphs of finite
simple graphs: `sumDiameter (G.induce U) ≤ sumDiameter G` for every `G : SimpleGraph (Fin n)` and
`U : Set (Fin n)`. -/
def QuestionMonotonicityInducedSubgraph : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (U : Set (Fin n)),
    sumDiameter (G.induce U) ≤ sumDiameter G

/-- Definitional unfolding of `QuestionMonotonicityInducedSubgraph`. -/
lemma questionMonotonicityInducedSubgraph_def :
    QuestionMonotonicityInducedSubgraph =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (U : Set (Fin n)),
        sumDiameter (G.induce U) ≤ sumDiameter G := rfl

/-- Every simple graph on a subsingleton vertex type (`0` or `1` vertices) has `sumDiameter = 0`. -/
lemma sumDiameter_eq_zero_of_subsingleton {W : Type*} [Subsingleton W] (H : SimpleGraph W) :
    sumDiameter H = 0 := by
  by_cases hW : Nonempty W
  · obtain ⟨w₀⟩ := hW
    let L : Finset ℤ := {1}
    have hsubL : Subsingleton L :=
      ⟨fun a b ↦ Subtype.ext ((mem_singleton.mp a.2).trans (mem_singleton.mp b.2).symm)⟩
    let eqv : W ⊕ Fin 0 ≃ L :=
      { toFun := fun | .inl _ => ⟨1, mem_singleton_self 1⟩ | .inr j => j.elim0
        invFun := fun _ ↦ .inl w₀
        left_inv := fun | .inl w => congrArg Sum.inl (Subsingleton.elim w₀ w) | .inr j => j.elim0
        right_inv := fun x ↦ Subsingleton.elim _ x }
    let e : addIsolated H 0 ≃g inducedSumGraph L :=
      { toEquiv := eqv
        map_rel_iff' := fun {x y} ↦ iff_of_false
          (fun h ↦ (inducedSumGraph L).ne_of_adj h (Subsingleton.elim _ _))
          (fun h ↦ match x, y, h with
            | .inl u, .inl v, h =>
                H.ne_of_adj (addIsolated_adj_inl_inl.mp h) (Subsingleton.elim u v)
            | .inl _, .inr j, _ => j.elim0
            | .inr i, _, _ => i.elim0) }
    have hle := sumDiameter_le_of_labeling ⟨(isPositiveLabels_def L).mpr (by decide), 0, ⟨e⟩⟩
    have hrL : labelRange L = 0 := by rw [labelRange_of_nonempty (L := L) ⟨1, by decide⟩]; decide
    omega
  · have : IsEmpty W := not_nonempty_iff.mp hW
    have : IsEmpty (∅ : Finset ℤ) := ⟨fun x ↦ notMem_empty x.1 x.2⟩
    let e : addIsolated H 0 ≃g inducedSumGraph ∅ :=
      { toEquiv := Equiv.equivOfIsEmpty _ _, map_rel_iff' := fun {x} ↦ isEmptyElim x }
    have hle := sumDiameter_le_of_labeling ⟨isPositiveLabels_empty, 0, ⟨e⟩⟩
    rw [labelRange_empty] at hle; omega

/-- Complete graphs satisfy induced-subgraph monotonicity of `sumDiameter`: for every `n : ℕ` and
`U : Set (Fin n)`, `sumDiameter ((⊤ : SimpleGraph (Fin n)).induce U)` is at most
`sumDiameter (⊤ : SimpleGraph (Fin n))`. -/
theorem sumDiameter_induce_top_le (n : ℕ) (U : Set (Fin n)) :
    sumDiameter ((⊤ : SimpleGraph (Fin n)).induce U) ≤
      sumDiameter (⊤ : SimpleGraph (Fin n)) := by
  classical
  let m := Fintype.card U
  have hm_le : m ≤ n :=
    (Fintype.card_le_of_injective (Subtype.val : U → Fin n) Subtype.val_injective).trans_eq
      (Fintype.card_fin n)
  let eqv : U ≃ Fin m := Fintype.equivFin U
  let iso : (⊤ : SimpleGraph (Fin n)).induce U ≃g (⊤ : SimpleGraph (Fin m)) :=
    { toEquiv := eqv
      map_rel_iff' := fun {x y} ↦ (SimpleGraph.top_adj _ _).trans
        (eqv.injective.ne_iff.trans
          (Subtype.val_injective.ne_iff.symm.trans (SimpleGraph.top_adj x.1 y.1).symm)) }
  rw [sumDiameter_eq_of_iso iso]
  by_cases hm2 : 2 ≤ m
  · rw [(sumDiameter_completeGraph_eq_spum hm2).1,
      (sumDiameter_completeGraph_eq_spum (hm2.trans hm_le)).1]
    omega
  · have : Subsingleton (Fin m) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    rw [sumDiameter_eq_zero_of_subsingleton]; exact Nat.zero_le _

/-! ### 3. Edge Deletion, Edge Contraction, and Edge Addition (Propositions 11.4 & 11.5) -/

private lemma sumDiameter_le_of_reinsertVertex {V W : Type*} [Finite V] [Nonempty V]
    [Finite W] {G : SimpleGraph V} (hno : ∀ w : V, ¬ G.IsIsolated w)
    (H : SimpleGraph W) (K : Finset V) (M : Finset {x : V // x ∈ K})
    (φ : {x : V // x ∈ K} ⊕ Unit ≃ W)
    (hH_inl : ∀ x y : {x : V // x ∈ K}, H.Adj (φ (.inl x)) (φ (.inl y)) ↔ G.Adj x.1 y.1)
    (hH_inr : ∀ x : {x : V // x ∈ K}, H.Adj (φ (.inl x)) (φ (.inr ())) ↔ x ∈ M) :
    sumDiameter H ≤ 4 * sumDiameter G - 1 := by
  classical
  cases nonempty_fintype V; cases nonempty_fintype W
  let r := sumDiameter G; have hr2 := two_le_sumDiameter_of_no_isolated hno
  obtain ⟨f₂, E₂, hf₂_inj, _, hf₂_bd, hE₂_bd, hadj₂⟩ := exists_doubled_even_labeling hno
  let b : ℤ := 2 * (r : ℤ) + 1
  let fK : {x : V // x ∈ K} → ℤ := fun x ↦ f₂ x.1
  let L : Finset ℤ := univ.image fK ∪ {b} ∪ E₂ ∪ M.image (fun x ↦ b + fK x)
  have hL_bd : ∀ z ∈ L, 2 * (r : ℤ) ≤ z ∧ z ≤ 6 * r - 1 := fun z hz ↦ by
    simp only [L, fK, mem_union, mem_image, mem_univ, true_and, mem_singleton] at hz
    rcases hz with (((⟨x, rfl⟩ | rfl) | hE) | ⟨x, _, rfl⟩)
    · have := hf₂_bd x.1; omega
    · dsimp [b]; omega
    · have := hE₂_bd z hE; omega
    · have := hf₂_bd x.1; dsimp [b]; omega
  let g₀ : {x : V // x ∈ K} ⊕ Unit → ℤ := Sum.elim fK (fun _ ↦ b)
  let g : W → ℤ := g₀ ∘ φ.symm
  have hfK_inj : Function.Injective fK := fun x y h ↦ Subtype.ext (hf₂_inj h)
  have hg₀_inj : Function.Injective g₀ := by
    rintro (x | _) (y | _) hEq
    · exact congrArg Sum.inl (hfK_inj hEq)
    · have := hf₂_bd x.1; dsimp [g₀, fK, b] at hEq; omega
    · have := hf₂_bd y.1; dsimp [g₀, fK, b] at hEq; omega
    · rfl
  have hg_inj : Function.Injective g := hg₀_inj.comp φ.symm.injective
  have hg_img : univ.image g = univ.image fK ∪ {b} := by
    ext z
    simp only [g, Function.comp_apply, mem_image, mem_univ, true_and, mem_union, mem_singleton]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hp : φ.symm w with x | ⟨⟩
      · exact Or.inl ⟨x, by simpa [g₀, hp] using hw⟩
      · exact Or.inr (by simpa [g₀, hp] using hw.symm)
    · rcases h with ⟨x, rfl⟩ | rfl
      · exact ⟨φ (.inl x), by simp [g₀]⟩
      · exact ⟨φ (.inr ()), by simp [g₀]⟩
  have hg_mem : ∀ w : W, g w ∈ L := fun w ↦
    mem_union_left _ (mem_union_left _ (hg_img ▸ mem_image_of_mem g (mem_univ w)))
  have hKb : ∀ x : {x : V // x ∈ K}, b + fK x ∈ L ↔ x ∈ M := fun x ↦ by
    refine ⟨fun hm ↦ ?_, fun hx ↦ mem_union_right _ (mem_image_of_mem _ hx)⟩
    have := hf₂_bd x.1
    simp only [L, fK, mem_union, mem_image, mem_univ, true_and, mem_singleton] at hm
    rcases hm with (((⟨y, hy⟩ | hb) | hE) | ⟨y, hyM, hy⟩)
    · exfalso; have := hf₂_bd y.1; dsimp [b] at hy; omega
    · exfalso; dsimp [b] at hb; omega
    · exfalso; have := hE₂_bd _ hE; dsimp [b] at this; omega
    · exact (hfK_inj (show fK y = fK x by dsimp [fK]; omega)) ▸ hyM
  have hadj : ∀ w₁ w₂ : W, w₁ ≠ w₂ → (H.Adj w₁ w₂ ↔ g w₁ + g w₂ ∈ L) := fun w₁ w₂ hwne ↦ by
    obtain ⟨p₁, rfl⟩ := φ.surjective w₁; obtain ⟨p₂, rfl⟩ := φ.surjective w₂
    have hpne : p₁ ≠ p₂ := fun h ↦ hwne (congrArg φ h)
    simp only [g, Function.comp_apply, Equiv.symm_apply_apply]
    rcases p₁ with x | ⟨⟩ <;> rcases p₂ with y | ⟨⟩
    · rw [hH_inl x y, hadj₂ x.1 y.1]
      have hxy : x.1 ≠ y.1 := fun h ↦ hpne (congrArg Sum.inl (Subtype.ext h))
      refine ⟨fun ⟨_, hm⟩ ↦ mem_union_left _ (mem_union_right _ hm), fun hm ↦ ⟨hxy, ?_⟩⟩
      have := hf₂_bd x.1; have := hf₂_bd y.1; have := hf₂_inj.ne hxy
      simp only [L, g₀, fK, Sum.elim_inl, mem_union, mem_image, mem_univ, true_and,
        mem_singleton] at hm
      rcases hm with (((⟨z, hz⟩ | hb) | hE) | ⟨z, _, hz⟩)
      · exfalso; have := hf₂_bd z.1; omega
      · exfalso; dsimp [b] at hb; omega
      · exact hE
      · exfalso; have := hf₂_bd z.1; dsimp [b] at hz; omega
    · rw [hH_inr x]; dsimp [g₀]; rw [add_comm]; exact (hKb x).symm
    · rw [H.adj_comm, hH_inr y]; dsimp [g₀]; exact (hKb y).symm
    · exact absurd rfl hpne
  have hiso : ∀ z ∈ L \ univ.image g, ∀ y ∈ L, z ≠ y → z + y ∉ L := fun z hz y hy _ hsum ↦ by
    rw [hg_img, mem_sdiff] at hz; have := hL_bd y hy; have := hL_bd (z + y) hsum
    have hz1 := hz.1; simp only [L, mem_union] at hz1
    rcases hz1 with ((hV | hzE) | hzM)
    · exact hz.2 (mem_union.mpr hV)
    · have := hE₂_bd z hzE; omega
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hzM; have := hf₂_bd x.1; dsimp [fK, b] at *; omega
  let e := isoOfVertexMap H L g hg_inj hg_mem hadj hiso
  have hrng := labelRange_le_of_subset_Icc ⟨g (φ (.inr ())), hg_mem (φ (.inr ()))⟩ hL_bd
  have hle := sumDiameter_le_of_labeling ⟨fun z hz ↦ by have := (hL_bd z hz).1; omega, _, ⟨e⟩⟩
  omega

private noncomputable def eraseEquivSumUnit {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    {x : V // x ∈ univ.erase v} ⊕ Unit ≃ V where
  toFun := Sum.elim Subtype.val (fun _ ↦ v)
  invFun w := if hw : w = v then .inr () else .inl ⟨w, mem_erase.mpr ⟨hw, mem_univ w⟩⟩
  left_inv
    | .inl x => by
        have hxv : x.1 ≠ v := (mem_erase.mp x.2).1
        simp [hxv]
    | .inr () => by simp
  right_inv w := by by_cases hw : w = v <;> simp [hw]

private lemma sym2_ne_of_ne_right {V : Type*} {a b u v : V} (ha : a ≠ v) (hb : b ≠ v) :
    s(a, b) ≠ s(u, v) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨_, hbv⟩ | ⟨hav, _⟩
  · exact hb hbv
  · exact ha hav

/-- Deleting an edge `e = s(u, v)` from a finite simple graph `G` without isolated vertices
satisfies `sumDiameter (G.deleteEdges {s(u, v)}) ≤ 4 * sumDiameter G - 1`. -/
theorem sumDiameter_deleteEdge_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno : ∀ w : V, ¬ G.IsIsolated w) {u v : V} (hadj : G.Adj u v) :
    sumDiameter (G.deleteEdges {s(u, v)}) ≤ 4 * sumDiameter G - 1 := by
  classical
  cases nonempty_fintype V
  have : Nonempty V := ⟨u⟩
  let K : Finset V := univ.erase v
  let uK : {x : V // x ∈ K} := ⟨u, mem_erase.mpr ⟨hadj.ne, mem_univ u⟩⟩
  let M : Finset {x : V // x ∈ K} := (univ.filter (fun x : {x : V // x ∈ K} ↦ G.Adj x.1 v)).erase uK
  refine sumDiameter_le_of_reinsertVertex hno (G.deleteEdges {s(u, v)}) K M (eraseEquivSumUnit v)
    (fun x y ↦ ?_) (fun x ↦ ?_)
  · change (G.deleteEdges {s(u, v)}).Adj x.1 y.1 ↔ G.Adj x.1 y.1
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    exact and_iff_left (sym2_ne_of_ne_right (mem_erase.mp x.2).1 (mem_erase.mp y.2).1)
  · change (G.deleteEdges {s(u, v)}).Adj x.1 v ↔ x ∈ M
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, mem_erase, mem_filter]
    have hxv : x.1 ≠ v := (mem_erase.mp x.2).1
    have hsym : s(x.1, v) = s(u, v) ↔ x = uK := by
      rw [Sym2.eq_iff, Subtype.ext_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd h2.1 hxv),
        fun h ↦ Or.inl ⟨h, rfl⟩⟩
    rw [hsym]; exact ⟨fun ⟨ha, hne⟩ ↦ ⟨hne, mem_univ x, ha⟩, fun ⟨hne, _, ha⟩ ↦ ⟨ha, hne⟩⟩

/-- Contracting an edge `e = s(u, v)` in a finite simple graph `G` without isolated vertices
satisfies `sumDiameter (G.contractEdge s(u, v)) ≤ 4 * sumDiameter G - 1`. -/
theorem sumDiameter_contractEdge_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno : ∀ w : V, ¬ G.IsIsolated w) {u v : V} (hadj : G.Adj u v) :
    sumDiameter (G.contractEdge s(u, v)) ≤ 4 * sumDiameter G - 1 := by
  classical
  cases nonempty_fintype V
  have : Nonempty V := ⟨u⟩
  let K : Finset V := (univ.erase u).erase v
  let M : Finset {x : V // x ∈ K} := univ.filter (fun x ↦ G.Adj x.1 u ∨ G.Adj x.1 v)
  have hxK : ∀ x : {x : V // x ∈ K}, x.1 ≠ v ∧ x.1 ≠ u := fun x ↦
    ⟨(mem_erase.mp x.2).1, (mem_erase.mp (mem_erase.mp x.2).2).1⟩
  let ψ₁ : {x : V // x ∈ K} ⊕ Unit ≃ {w : V // w ≠ v} :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, (hxK x).1⟩) (fun _ ↦ ⟨u, hadj.ne⟩)
      invFun := fun w ↦ if hwu : w.1 = u then .inr ()
        else .inl ⟨w.1, mem_erase.mpr ⟨w.2, mem_erase.mpr ⟨hwu, mem_univ w.1⟩⟩⟩
      left_inv := fun
        | .inl x => by have := (hxK x).2; simp [this]
        | .inr () => by simp
      right_inv := fun w ↦ by
        by_cases hwu : w.1 = u
        · exact Subtype.ext (by simp [hwu])
        · simp [hwu] }
  let ψ₂ : {w : V // w ≠ v} ≃ Quotient (SimpleGraph.edgeSetoid s(u, v)) :=
    Equiv.ofBijective (fun w ↦ SimpleGraph.contractProj s(u, v) w.1) ⟨by
      rintro w₁ w₂ hEq
      rcases SimpleGraph.contractProj_eq_iff.mp hEq with h | h
      · exact Subtype.ext h
      · exact absurd h (sym2_ne_of_ne_right w₁.2 w₂.2), fun c ↦ by
      obtain ⟨w, rfl⟩ := Quotient.exists_rep c
      by_cases hwv : w = v
      · subst hwv; exact ⟨⟨u, hadj.ne⟩, SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl)⟩
      · exact ⟨⟨w, hwv⟩, rfl⟩⟩
  let φ := ψ₁.trans ψ₂
  have hproj_inl : ∀ (x : {x : V // x ∈ K}) (z : V),
      SimpleGraph.contractProj s(u, v) z = φ (.inl x) ↔ z = x.1 := fun x z ↦ by
    change SimpleGraph.contractProj s(u, v) z = SimpleGraph.contractProj s(u, v) x.1 ↔ z = x.1
    rw [SimpleGraph.contractProj_eq_iff]
    refine ⟨fun h ↦ h.elim id fun hs ↦ ?_, Or.inl⟩
    rcases Sym2.eq_iff.mp hs with ⟨_, hxv⟩ | ⟨_, hxu⟩
    · exact absurd hxv (hxK x).1
    · exact absurd hxu (hxK x).2
  have hproj_inr : ∀ z : V,
      SimpleGraph.contractProj s(u, v) z = φ (.inr ()) ↔ z = u ∨ z = v := fun z ↦ by
    change SimpleGraph.contractProj s(u, v) z = SimpleGraph.contractProj s(u, v) u ↔ z = u ∨ z = v
    rw [SimpleGraph.contractProj_eq_iff, Sym2.eq_iff]
    exact ⟨fun h ↦ h.elim Or.inl fun h2 ↦ h2.elim (fun h3 ↦ Or.inl h3.1) (fun h3 ↦ Or.inr h3.1),
      fun h ↦ h.elim Or.inl fun hzv ↦ Or.inr (Or.inr ⟨hzv, rfl⟩)⟩
  refine sumDiameter_le_of_reinsertVertex hno (G.contractEdge s(u, v)) K M φ
    (fun x y ↦ ?_) (fun x ↦ ?_)
  · rw [SimpleGraph.contractEdge_adj_iff]
    refine ⟨fun ⟨_, z₁, z₂, hz, hz₁, hz₂⟩ ↦ ?_, fun ha ↦ ?_⟩
    · rwa [(hproj_inl x z₁).mp hz₁, (hproj_inl y z₂).mp hz₂] at hz
    · refine ⟨fun hEq ↦ G.ne_of_adj ha ((hproj_inl y x.1).mp hEq), x.1, y.1, ha,
        (hproj_inl x x.1).mpr rfl, (hproj_inl y y.1).mpr rfl⟩
  · rw [SimpleGraph.contractEdge_adj_iff, mem_filter]
    refine ⟨fun ⟨_, z₁, z₂, hz, hz₁, hz₂⟩ ↦ ⟨mem_univ x, ?_⟩, fun ⟨_, ha⟩ ↦ ?_⟩
    · rw [(hproj_inl x z₁).mp hz₁] at hz
      exact ((hproj_inr z₂).mp hz₂).elim (fun h ↦ Or.inl (h ▸ hz)) (fun h ↦ Or.inr (h ▸ hz))
    · have hne_c : φ (.inl x) ≠ φ (.inr ()) := fun hEq ↦ by
        rcases (hproj_inr x.1).mp hEq with hxu | hxv
        · exact (hxK x).2 hxu
        · exact (hxK x).1 hxv
      rcases ha with hau | hav
      · exact ⟨hne_c, x.1, u, hau, (hproj_inl x x.1).mpr rfl, (hproj_inr u).mpr (Or.inl rfl)⟩
      · exact ⟨hne_c, x.1, v, hav, (hproj_inl x x.1).mpr rfl, (hproj_inr v).mpr (Or.inr rfl)⟩

/-- Adding a missing edge `e = s(u, v)` (`u ≠ v`, `¬ G.Adj u v`) to a finite simple graph `G`
without isolated vertices satisfies
`sumDiameter (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) ≤ 4 * sumDiameter G - 1`. -/
theorem sumDiameter_addEdge_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno : ∀ w : V, ¬ G.IsIsolated w) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    sumDiameter (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) ≤ 4 * sumDiameter G - 1 := by
  classical
  cases nonempty_fintype V
  have : Nonempty V := ⟨u⟩
  let K : Finset V := univ.erase v
  let uK : {x : V // x ∈ K} := ⟨u, mem_erase.mpr ⟨hne, mem_univ u⟩⟩
  let Nv : Finset {x : V // x ∈ K} := univ.filter (fun x ↦ G.Adj x.1 v)
  have hu_nmem : uK ∉ Nv := fun hm ↦ hnadj (mem_filter.mp hm).2
  let M : Finset {x : V // x ∈ K} := Nv.cons uK hu_nmem
  refine sumDiameter_le_of_reinsertVertex hno (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) K M
    (eraseEquivSumUnit v) (fun x y ↦ ?_) (fun x ↦ ?_)
  · change (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj x.1 y.1 ↔ G.Adj x.1 y.1
    rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
    exact or_iff_left fun ⟨hs, _⟩ ↦
      sym2_ne_of_ne_right (mem_erase.mp x.2).1 (mem_erase.mp y.2).1 hs
  · change (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj x.1 v ↔ x ∈ M
    rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, mem_cons,
      mem_filter]
    have hxv : x.1 ≠ v := (mem_erase.mp x.2).1
    have hsym : s(x.1, v) = s(u, v) ↔ x = uK := by
      rw [Sym2.eq_iff, Subtype.ext_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd h2.1 hxv),
        fun h ↦ Or.inl ⟨h, rfl⟩⟩
    rw [hsym]
    exact ⟨fun h ↦ h.elim (fun ha ↦ Or.inr ⟨mem_univ x, ha⟩) (fun ⟨hx, _⟩ ↦ Or.inl hx),
      fun h ↦ h.elim (fun hx ↦ Or.inr ⟨hx, hxv⟩) (fun ⟨_, ha⟩ ↦ Or.inl ha)⟩

end Papers.arxiv_2107_09025
