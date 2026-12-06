module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12879.Defs
public import Papers.arxiv_2108_12879.SimpleRing
public import Papers.arxiv_2108_12879.WheelPlanarity
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import PaperLib.Combinatorics.GraphMinor.CliqueSum
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSubdivision
import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
import PaperLib.Combinatorics.StructuralDecomposition.WagnerEdgeSurgery
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap

/-!
# Edge-Maximal Simple Rings, Connectivity, Triangulation, and Boundary Contraction

This module supplies the structural planarity and clique-sum lemmas needed for **Lemma 15**
(`Papers.arxiv_2108_12879.HadwigerBound`):
* Clique-sum splitting of blowup graphs (`hadwigerNum_le_max_of_clique_split`,
  `blowupGraph_hadwigerNum_le_max_of_split`).
* Edge-maximality (`IsEdgeMaximalOuterPlane`, `exists_edgeMaximal_simpleRing`), `2`-connectivity
  and non-existence of `none`-cuts (`wheelExtend_isVertexConnected_two`, `not_twoCut_none`),
  and triangulation of `3`-connected edge-maximal wheel extensions
  (`threeConnected_edgeMaximal_triangulated`).
* Boundary-vertex contraction preserving `IsOuterPlaneGraph`
  (`contractBoundaryVertex_isOuterPlaneGraph`).
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph

/-! ### 1. Clique-Sum Splitting Helpers -/

section CliqueSumSplit

/-- **Graph Split Along a Clique Separator**: if `V₁ ∪ V₂ = univ`, `V₁ ∩ V₂ = S`, `G.IsClique S`,
and every edge of `G` lies in `V₁` or `V₂`, then `η(G) ≤ max (η(G[V₁])) (η(G[V₂]))`. -/
theorem hadwigerNum_le_max_of_clique_split {V : Type*} [Finite V] {G : SimpleGraph V}
    {S V₁ V₂ : Set V} (hS : G.IsClique S) (hcov : V₁ ∪ V₂ = Set.univ) (hint : V₁ ∩ V₂ = S)
    (hedge : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂)) :
    hadwiger G ≤ max (hadwiger (G.induce V₁)) (hadwiger (G.induce V₂)) := by
  classical
  have hS1 : S ⊆ V₁ := hint ▸ Set.inter_subset_left
  have hS2 : S ⊆ V₂ := hint ▸ Set.inter_subset_right
  let g₁ : Copy (completeGraph S) (G.induce V₁) :=
    ⟨⟨fun x ↦ ⟨x.1, hS1 x.2⟩, fun {a b} hab ↦ hS a.2 b.2 (Subtype.coe_ne_coe.mpr hab)⟩,
      fun a b h ↦ Subtype.ext (congrArg (Subtype.val : V₁ → V) h)⟩
  let g₂ : Copy (completeGraph S) (G.induce V₂) :=
    ⟨⟨fun x ↦ ⟨x.1, hS2 x.2⟩, fun {a b} hab ↦ hS a.2 b.2 (Subtype.coe_ne_coe.mpr hab)⟩,
      fun a b h ↦ Subtype.ext (congrArg (Subtype.val : V₂ → V) h)⟩
  -- Embed `G` as a subgraph (`Copy`) of `cliqueSum g₁ g₂`.
  let φ : V → Quotient (amalgSetoid g₁ g₂) := fun v ↦
    if h1 : v ∈ V₁ then amalgInl g₁ g₂ ⟨v, h1⟩
    else amalgInr g₁ g₂ ⟨v, by
      have : v ∈ V₁ ∪ V₂ := hcov.symm ▸ Set.mem_univ v
      exact this.resolve_left h1⟩
  have hφ_inl : ∀ (v : V) (h1 : v ∈ V₁), φ v = amalgInl g₁ g₂ ⟨v, h1⟩ := fun v h1 ↦
    dite_eq_left h1
  have hφ_inr : ∀ (v : V) (h2 : v ∈ V₂), φ v = amalgInr g₁ g₂ ⟨v, h2⟩ := by
    intro v h2
    dsimp only [φ]
    split_ifs with h1
    · have hvS : v ∈ S := hint ▸ ⟨h1, h2⟩
      exact amalgInl_apply_f₁_eq_amalgInr g₁ g₂ ⟨v, hvS⟩
    · rfl
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    by_cases hu1 : u ∈ V₁ <;> by_cases hv1 : v ∈ V₁
    · rw [hφ_inl u hu1, hφ_inl v hv1] at huv
      exact congrArg Subtype.val (amalgInl_injective g₁.injective g₂.injective huv)
    · have hv2 : v ∈ V₂ := (hcov.symm ▸ Set.mem_univ v : v ∈ V₁ ∪ V₂).resolve_left hv1
      rw [hφ_inl u hu1, hφ_inr v hv2] at huv
      obtain ⟨s, hs1, hs2⟩ := (amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mp huv
      exact (congrArg Subtype.val hs1).symm.trans (congrArg Subtype.val hs2)
    · have hu2 : u ∈ V₂ := (hcov.symm ▸ Set.mem_univ u : u ∈ V₁ ∪ V₂).resolve_left hu1
      rw [hφ_inr u hu2, hφ_inl v hv1] at huv
      obtain ⟨s, hs1, hs2⟩ := (amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mp huv.symm
      exact (congrArg Subtype.val hs2).symm.trans (congrArg Subtype.val hs1)
    · have hu2 : u ∈ V₂ := (hcov.symm ▸ Set.mem_univ u : u ∈ V₁ ∪ V₂).resolve_left hu1
      have hv2 : v ∈ V₂ := (hcov.symm ▸ Set.mem_univ v : v ∈ V₁ ∪ V₂).resolve_left hv1
      rw [hφ_inr u hu2, hφ_inr v hv2] at huv
      exact congrArg Subtype.val (amalgInr_injective g₁.injective g₂.injective huv)
  have hφ_adj : ∀ {u v}, G.Adj u v → (cliqueSum g₁ g₂).Adj (φ u) (φ v) := by
    intro u v huv
    rcases hedge huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
    · rw [hφ_inl u hu1, hφ_inl v hv1]
      exact hSum_adj_iff.mpr (Or.inl ⟨⟨u, hu1⟩, ⟨v, hv1⟩, huv, rfl, rfl⟩)
    · rw [hφ_inr u hu2, hφ_inr v hv2]
      exact hSum_adj_iff.mpr (Or.inr ⟨⟨u, hu2⟩, ⟨v, hv2⟩, huv, rfl, rfl⟩)
  have hcopy : Copy G (cliqueSum g₁ g₂) := ⟨⟨φ, hφ_adj⟩, hφ_inj⟩
  exact (hadwiger_mono_isMinor hcopy.isMinor).trans (fact_cliqueSum_hadwigerNum g₁ g₂ ⟨le_rfl,
    fun _ _ h _ ↦ h⟩)

/-- **Blowup Split Along a Clique Separator of the Reduct**: if `V₁ ∪ V₂ = univ`, `V₁ ∩ V₂ = S`,
`Q_hat.IsClique S`, and every edge of `Q_hat` lies in `V₁` or `V₂`, then
`η(blowup(Q_hat, O)) ≤ max (η(blowup(Q_hat[V₁], O ∩ V₁))) (η(blowup(Q_hat[V₂], O ∩ V₂)))`. -/
theorem blowupGraph_hadwigerNum_le_max_of_split {V : Type*} [Finite V] {Q_hat : SimpleGraph V}
    {O S V₁ V₂ : Set V} (hS : Q_hat.IsClique S) (hcov : V₁ ∪ V₂ = Set.univ) (hint : V₁ ∩ V₂ = S)
    (hedge : ∀ ⦃u v : V⦄, Q_hat.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂)) :
    hadwiger (blowupGraph Q_hat O) ≤
      max (hadwiger (blowupGraph (Q_hat.induce V₁) {x : V₁ | x.1 ∈ O}))
          (hadwiger (blowupGraph (Q_hat.induce V₂) {x : V₂ | x.1 ∈ O})) := by
  let Z := blowupGraph Q_hat O
  let BS : Set (BlowupVert O) := blowupProj ⁻¹' S
  let BV₁ : Set (BlowupVert O) := blowupProj ⁻¹' V₁
  let BV₂ : Set (BlowupVert O) := blowupProj ⁻¹' V₂
  have hBS : Z.IsClique BS := by
    intro x hx y hy hxy
    refine ⟨hxy, ?_⟩
    by_cases hp : blowupProj x = blowupProj y
    · exact Or.inl hp
    · exact Or.inr (hS hx hy hp)
  have hBcov : BV₁ ∪ BV₂ = Set.univ := by
    ext x; simp only [BV₁, BV₂, Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    exact (hcov.symm ▸ Set.mem_univ (blowupProj x) : blowupProj x ∈ V₁ ∪ V₂)
  have hBint : BV₁ ∩ BV₂ = BS := by
    ext x; simp only [BV₁, BV₂, BS, Set.mem_inter_iff, Set.mem_preimage]
    exact Set.ext_iff.mp hint (blowupProj x)
  have hBedge : ∀ ⦃x y : BlowupVert O⦄, Z.Adj x y → (x ∈ BV₁ ∧ y ∈ BV₁) ∨ (x ∈ BV₂ ∧ y ∈ BV₂) := by
    intro x y ⟨_, h⟩
    rcases h with heq | hadj
    · rcases (hcov.symm ▸ Set.mem_univ (blowupProj x) : blowupProj x ∈ V₁ ∪ V₂) with h1 | h2
      · exact Or.inl ⟨h1, by change blowupProj y ∈ V₁; rwa [← heq]⟩
      · exact Or.inr ⟨h2, by change blowupProj y ∈ V₂; rwa [← heq]⟩
    · exact hedge hadj
  have hmain := hadwigerNum_le_max_of_clique_split hBS hBcov hBint hBedge
  -- Isomorphisms `Z.induce (blowupProj ⁻¹' U) ≃g blowupGraph (Q_hat.induce U) {x : U | x.1 ∈ O}`!
  have hiso : ∀ (U : Set V),
      Nonempty (Z.induce (blowupProj ⁻¹' U) ≃g blowupGraph (Q_hat.induce U) {x : U | x.1 ∈ O}) := by
    intro U
    refine ⟨{
      toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | .inl v, hv => .inl ⟨v, hv⟩
        | .inr ⟨v, hvO⟩, hv => .inr ⟨⟨v, hv⟩, hvO⟩
      invFun := fun y ↦ match y with
        | .inl ⟨v, hv⟩ => ⟨.inl v, hv⟩
        | .inr ⟨⟨v, hv⟩, hvO⟩ => ⟨.inr ⟨v, hvO⟩, hv⟩
      left_inv := by rintro ⟨v | ⟨v, hvO⟩, hv⟩ <;> rfl
      right_inv := by rintro (⟨v, hv⟩ | ⟨⟨v, hv⟩, hvO⟩) <;> rfl
      map_rel_iff' := by
        rintro ⟨x₁ | ⟨x₁, hx₁O⟩, hx₁⟩ ⟨x₂ | ⟨x₂, hx₂O⟩, hx₂⟩
        · simp only [Z, SimpleGraph.induce_adj, blowupGraph_adj, Equiv.coe_fn_mk,
            blowupProj_inl]
          simp [Subtype.ext_iff]
        · simp only [Z, SimpleGraph.induce_adj, blowupGraph_adj, Equiv.coe_fn_mk,
            blowupProj_inl, blowupProj_inr]
          simp [Subtype.ext_iff]
        · simp only [Z, SimpleGraph.induce_adj, blowupGraph_adj, Equiv.coe_fn_mk,
            blowupProj_inl, blowupProj_inr]
          simp [Subtype.ext_iff]
        · simp only [Z, SimpleGraph.induce_adj, blowupGraph_adj, Equiv.coe_fn_mk,
            blowupProj_inr]
          simp [Subtype.ext_iff] }⟩
  obtain ⟨e₁⟩ := hiso V₁
  obtain ⟨e₂⟩ := hiso V₂
  have h1 : hadwiger (Z.induce BV₁) ≤
      hadwiger (blowupGraph (Q_hat.induce V₁) {x : V₁ | x.1 ∈ O}) :=
    hadwiger_mono_isMinor e₁.toCopy.isMinor
  have h2 : hadwiger (Z.induce BV₂) ≤
      (hadwiger (blowupGraph (Q_hat.induce V₂) {x : V₂ | x.1 ∈ O})) :=
    hadwiger_mono_isMinor e₂.toCopy.isMinor
  exact hmain.trans (max_le_max h1 h2)

end CliqueSumSplit

/-! ### 2. Edge-Maximality, Connectivity, and Triangulation of `wheelExtend Q* B` -/

section MaximalSimpleRing

variable {V : Type*}

/-- Edge-maximality of an outer-face plane graph `(Q_hat, B)`: no non-edge of `Q_hat` can be added
while preserving `IsOuterPlaneGraph _ B`. -/
@[expose]
def IsEdgeMaximalOuterPlane (Q_hat : SimpleGraph V) (B : List V) : Prop :=
  IsOuterPlaneGraph Q_hat B ∧
    ∀ ⦃u v : V⦄, u ≠ v → ¬ Q_hat.Adj u v → ¬ IsOuterPlaneGraph (addEdgeGraph Q_hat u v) B

/-- Every finite simple ring `(Q_hat, B)` embeds as a spanning subgraph of an edge-maximal simple
ring `(Q*, B)` on the same vertex set and outer face. -/
theorem exists_edgeMaximal_simpleRing [Finite V] {Q_hat : SimpleGraph V} {B : List V}
    (hsr : IsSimpleRing Q_hat B) :
    ∃ Q' : SimpleGraph V, Q_hat ≤ Q' ∧ IsSimpleRing Q' B ∧ IsEdgeMaximalOuterPlane Q' B := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ (m : ℕ) (G : SimpleGraph V),
      Fintype.card (Sym2 V) - G.edgeFinset.card = m → IsSimpleRing G B →
      ∃ Q' : SimpleGraph V, G ≤ Q' ∧ IsSimpleRing Q' B ∧ IsEdgeMaximalOuterPlane Q' B from
    h (Fintype.card (Sym2 V) - Q_hat.edgeFinset.card) Q_hat rfl hsr
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G hm hG
    by_cases hmax : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ¬ IsOuterPlaneGraph (addEdgeGraph G u v) B
    · exact ⟨G, le_rfl, hG, hG.1, hmax⟩
    · push Not at hmax
      obtain ⟨u, v, huv, hnadj, hpl'⟩ := hmax
      let G₁ := addEdgeGraph G u v
      have hle : G ≤ G₁ := le_addEdgeGraph G u v
      have hG₁_sr : IsSimpleRing G₁ B :=
        ⟨hpl', fun a ha b hb hab ↦ hle (hG.2.1 ha hb hab), hG.2.2⟩
      have hlt : G.edgeFinset.card < G₁.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he ↦ by
            rw [mem_edgeFinset] at he ⊢; exact edgeSet_mono hle he,
          fun heq ↦ hnadj (by
            have : s(u, v) ∈ G₁.edgeFinset := by
              rw [mem_edgeFinset, mem_edgeSet]; exact addEdgeGraph_adj_of_ne G huv
            rw [← heq, mem_edgeFinset, mem_edgeSet] at this; exact this)⟩
      have hle_u : G₁.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      obtain ⟨Q', hle2, hQsr, hQmax⟩ :=
        ih (Fintype.card (Sym2 V) - G₁.edgeFinset.card) (by omega) G₁ rfl hG₁_sr
      exact ⟨Q', hle.trans hle2, hQsr, hQmax⟩

/-- Adding `(some u, some v)` to `wheelExtend Q B` gives `wheelExtend (addEdgeGraph Q u v) B`. -/
lemma wheelExtend_addEdgeGraph (Q : SimpleGraph V) (B : List V) {u v : V} (huv : u ≠ v) :
    addEdgeGraph (wheelExtend Q B) (some u) (some v) = wheelExtend (addEdgeGraph Q u v) B := by
  ext x y
  rcases x with _ | a <;> rcases y with _ | b
  · simp
  · simp [addEdgeGraph_adj]
  · simp [addEdgeGraph_adj]
  · simp only [addEdgeGraph_adj, wheelExtend_adj_some_some, Option.some.injEq, ne_eq]
    constructor
    · rintro (⟨hne, h⟩ | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact ⟨hne, h.elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr⟩
      · exact ⟨huv, Or.inl (Or.inr ⟨huv, Or.inl ⟨rfl, rfl⟩⟩)⟩
      · exact ⟨huv.symm, Or.inl (Or.inr ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩)⟩
    · rintro ⟨hne, (h1 | ⟨_, h2⟩) | hcyc⟩
      · exact Or.inl ⟨hne, Or.inl h1⟩
      · exact Or.inr ⟨hne, h2⟩
      · exact Or.inl ⟨hne, Or.inr hcyc⟩

/-- In an edge-maximal outer-face plane graph `(Q, B)`, all cyclic boundary edges are already
present in `Q`. -/
lemma edgeMaximal_cyclicAdjacent {Q : SimpleGraph V} {B : List V}
    (hmax : IsEdgeMaximalOuterPlane Q B) {u v : V} (huv : u ≠ v) (hcyc : CyclicAdjacent B u v) :
    Q.Adj u v := by
  by_contra hnadj
  apply hmax.2 huv hnadj
  have heq : wheelExtend (addEdgeGraph Q u v) B = wheelExtend Q B := by
    rw [← wheelExtend_addEdgeGraph Q B huv]
    ext x y
    simp only [addEdgeGraph_adj]
    constructor
    · rintro (h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact h
      · exact ⟨huv, Or.inr hcyc⟩
      · exact ⟨huv.symm, Or.inr (cyclicAdjacent_symm hcyc)⟩
    · exact Or.inl
  exact ⟨hmax.1.1, heq ▸ hmax.1.2⟩

/-- Removing any single vertex from the cyclic boundary `B` of length `≥ 3` leaves the remaining
boundary vertices connected in `wheelExtend Q B` without passing through `none`. -/
lemma boundary_minus_one_connected {Q : SimpleGraph V} {B : List V} (hnd : B.Nodup)
    (hB3 : 3 ≤ B.length) (v : Option V) :
    ∀ {a b : V} (_ : a ∈ B) (_ : b ∈ B) (hav : some a ≠ v) (hbv : some b ≠ v),
      ((wheelExtend Q B).induce ({v, none}ᶜ : Set (Option V))).Reachable
        ⟨some a, by simp [hav]⟩ ⟨some b, by simp [hbv]⟩ := by
  intro a b ha hb hav hbv
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  -- Helper: a consecutive step `i → (i + 1) % k` in `B` is an edge of `wheelExtend Q B`.
  have hstep_adj : ∀ (i : ℕ) (hi : i < B.length),
      (wheelExtend Q B).Adj (some (B[i]'hi))
        (some (B[(i + 1) % B.length]'(Nat.mod_lt _ (by omega)))) := by
    intro i hi
    refine ⟨fun heq ↦ ?_, Or.inr ⟨⟨i, hi⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hmod : i = (i + 1) % B.length := (List.Nodup.getElem_inj_iff hnd).mp heq
    by_cases hlast : i + 1 < B.length
    · rw [Nat.mod_eq_of_lt hlast] at hmod; omega
    · have hlen_eq : i + 1 = B.length := by omega
      rw [hlen_eq, Nat.mod_self] at hmod; omega
  -- Helper: walking forward `d` steps from `i` avoiding `v`.
  have hwalk_fwd : ∀ (d i : ℕ) (hi : i < B.length)
      (hne : ∀ t ≤ d, some (B[(i + t) % B.length]'(Nat.mod_lt _ (by omega))) ≠ v),
      ((wheelExtend Q B).induce ({v, none}ᶜ : Set (Option V))).Reachable
        ⟨some (B[i]'hi), by
          have h0 := hne 0 (Nat.zero_le _)
          simp only [add_zero, Nat.mod_eq_of_lt hi] at h0
          simp [h0]⟩
        ⟨some (B[(i + d) % B.length]'(Nat.mod_lt _ (by omega))), by
          simp [hne d le_rfl]⟩ := by
    intro d
    induction d with
    | zero =>
      intro i hi _
      have heq : (i + 0) % B.length = i := by simp [Nat.mod_eq_of_lt hi]
      convert Reachable.refl _
    | succ d ih =>
      intro i hi hne
      have h1 := ih i hi (fun t ht ↦ hne t (by omega))
      set j := (i + d) % B.length
      have hj : j < B.length := Nat.mod_lt _ (by omega)
      have hj1 : (j + 1) % B.length = (i + (d + 1)) % B.length := by
        dsimp only [j]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have hadj : (wheelExtend Q B).Adj (some (B[j]'hj))
          (some (B[(i + (d + 1)) % B.length]'(Nat.mod_lt _ (by omega)))) := by
        convert hstep_adj j hj using 2
        simp [hj1]
      exact h1.trans (SimpleGraph.Adj.reachable hadj)
  -- Either the forward arc from `ia` to `ib` avoids `v`, or the forward arc from `ib` to `ia`
  -- avoids `v`!
  let d₁ := (ib + B.length - ia) % B.length
  let d₂ := (ia + B.length - ib) % B.length
  have hmod₁ : (ia + d₁) % B.length = ib := by
    dsimp only [d₁]
    by_cases hle : ia ≤ ib
    · have h1 : (ib + B.length - ia) % B.length = ib - ia := by
        rw [show ib + B.length - ia = (ib - ia) + B.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show ia + (ib - ia) = ib by omega, Nat.mod_eq_of_lt hib]
    · have h1 : (ib + B.length - ia) % B.length = ib + B.length - ia :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1, show ia + (ib + B.length - ia) = ib + B.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hib]
  by_cases hfwd : ∀ t ≤ d₁, some (B[(ia + t) % B.length]'(Nat.mod_lt _ (by omega))) ≠ v
  · have hr := hwalk_fwd d₁ ia hia hfwd
    convert hr using 2
    exact congrArg some (by simp only [hmod₁])
  · push Not at hfwd
    obtain ⟨t₀, ht₀, hv_eq⟩ := hfwd
    have hmod₂ : (ib + d₂) % B.length = ia := by
      dsimp only [d₂]
      by_cases hle : ib ≤ ia
      · have h1 : (ia + B.length - ib) % B.length = ia - ib := by
          rw [show ia + B.length - ib = (ia - ib) + B.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, show ib + (ia - ib) = ia by omega, Nat.mod_eq_of_lt hia]
      · have h1 : (ia + B.length - ib) % B.length = ia + B.length - ib :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1, show ib + (ia + B.length - ib) = ia + B.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hia]
    have ht₀_pos : 0 < t₀ := by
      by_contra h0
      have h0' : t₀ = 0 := by omega
      simp only [h0', add_zero, Nat.mod_eq_of_lt hia] at hv_eq
      exact hav hv_eq
    have ht₀_lt : t₀ < d₁ := by
      by_contra hge
      have hd' : t₀ = d₁ := by omega
      rw [hd'] at hv_eq
      simp only [hmod₁] at hv_eq
      exact hbv hv_eq
    have hd1_pos : 0 < d₁ := by omega
    have hd_sum : d₁ + d₂ = B.length := by
      dsimp only [d₁, d₂]
      by_cases hle : ia < ib
      · have h1 : (ib + B.length - ia) % B.length = ib - ia := by
          rw [show ib + B.length - ia = (ib - ia) + B.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have h2 : (ia + B.length - ib) % B.length = ia + B.length - ib :=
          Nat.mod_eq_of_lt (by omega)
        omega
      · by_cases heq : ia = ib
        · subst heq; simp [d₁] at hd1_pos
        · have h1 : (ib + B.length - ia) % B.length = ib + B.length - ia :=
            Nat.mod_eq_of_lt (by omega)
          have h2 : (ia + B.length - ib) % B.length = ia - ib := by
            rw [show ia + B.length - ib = (ia - ib) + B.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          omega
    have hrev : ∀ t ≤ d₂, some (B[(ib + t) % B.length]'(Nat.mod_lt _ (by omega))) ≠ v := by
      intro t ht heq
      have hBeq := Option.some.inj (heq.trans hv_eq.symm)
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp hBeq
      have h1 : (ib + t) % B.length = (ia + (d₁ + t)) % B.length := by
        rw [← hmod₁, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      rw [h1] at hidx
      have hsub_mod : ((ia + (d₁ + t)) - (ia + t₀)) % B.length = 0 :=
        Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' (by omega)).mp hidx.symm)
      have hdiff : d₁ + t - t₀ < B.length := by omega
      have hdiff_pos : 0 < d₁ + t - t₀ := by omega
      have hdiff_eq : (ia + (d₁ + t)) - (ia + t₀) = d₁ + t - t₀ := by omega
      rw [hdiff_eq, Nat.mod_eq_of_lt hdiff] at hsub_mod
      omega
    have hr := hwalk_fwd d₂ ib hib hrev
    have hr' : ((wheelExtend Q B).induce ({v, none}ᶜ : Set (Option V))).Reachable
        ⟨some (B[ib]'hib), by simp [hbv]⟩ ⟨some (B[ia]'hia), by simp [hav]⟩ := by
      convert hr using 2
      exact congrArg some (by simp only [hmod₂])
    exact hr'.symm

/-- For an edge-maximal outer-face plane graph `(Q, B)` with `3 ≤ B.length`, `wheelExtend Q B` is
`2`-vertex-connected. -/
theorem wheelExtend_isVertexConnected_two [Finite V] {Q : SimpleGraph V} {B : List V}
    (hmax : IsEdgeMaximalOuterPlane Q B) (hB3 : 3 ≤ B.length) :
    (wheelExtend Q B).IsVertexConnected 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hW := (isOuterPlaneGraph_iff_wagner _ _).mp hmax.1 |>.2
  have hcard : 3 ≤ Fintype.card (Option V) := by
    have hB_le : B.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hmax.1.1]; exact Finset.card_le_univ _
    rw [Fintype.card_option]; omega
  rw [isVertexConnected_two_iff_card]
  refine ⟨hcard, fun c ↦ ?_⟩
  -- Pick a basepoint `b₀ ∈ B` with `some b₀ ≠ c` (exists since `|B| ≥ 3`).
  have hex_b0 : ∃ b₀ ∈ B, some b₀ ≠ c := by
    rcases c with _ | v
    · exact ⟨B[0]'(by omega), List.getElem_mem _, by simp⟩
    · by_cases h0 : B[0]'(by omega) = v
      · refine ⟨B[1]'(by omega), List.getElem_mem _, fun heq ↦ ?_⟩
        have h10 := (Option.some.inj heq).trans h0.symm
        have := (List.Nodup.getElem_inj_iff hmax.1.1).mp h10
        omega
      · exact ⟨B[0]'(by omega), List.getElem_mem _, fun heq ↦ h0 (Option.some.inj heq)⟩
  obtain ⟨b₀, hb₀B, hb₀_ne⟩ := hex_b0
  let base : ({c}ᶜ : Set (Option V)) := ⟨some b₀, by simpa using hb₀_ne⟩
  have hne : Nonempty ({c}ᶜ : Set (Option V)) := ⟨base⟩
  -- Show EVERY vertex `x ≠ c` reaches `base` in `(wheelExtend Q B).induce {c}ᶜ`!
  suffices hreach : ∀ x : ({c}ᶜ : Set (Option V)),
      ((wheelExtend Q B).induce ({c}ᶜ : Set (Option V))).Reachable x base by
    exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩
  -- First, `none` (if `none ≠ c`) and every `some b` (`b ∈ B`, `some b ≠ c`) reach `base`.
  have hB_reach : ∀ (b : V) (hbB : b ∈ B) (hbc : some b ≠ c),
      ((wheelExtend Q B).induce ({c}ᶜ : Set (Option V))).Reachable
        ⟨some b, by simpa using hbc⟩ base := by
    intro b hbB hbc
    obtain ⟨p⟩ := boundary_minus_one_connected (Q := Q) hmax.1.1 hB3 c hbB hb₀B hbc hb₀_ne
    let f : ((wheelExtend Q B).induce ({c, none}ᶜ : Set (Option V))) →g
        ((wheelExtend Q B).induce ({c}ᶜ : Set (Option V))) :=
      ⟨fun z ↦ ⟨z.1, fun h ↦ z.2 (Or.inl (Set.mem_singleton_iff.mp h))⟩, fun h ↦ h⟩
    exact (p.map f).reachable
  have hnone_reach : ∀ (hc : none ≠ c),
      ((wheelExtend Q B).induce ({c}ᶜ : Set (Option V))).Reachable
        ⟨none, by simpa using hc⟩ base := fun hc ↦
    SimpleGraph.Adj.reachable (show (wheelExtend Q B).Adj none (some b₀) from hb₀B)
  -- Now prove by contradiction that every `x : {c}ᶜ` reaches `base`!
  intro x
  by_contra hnot
  -- `x` must be `some w` for some `w ∉ B`!
  have hx_w : ∃ w : V, x.1 = some w ∧ w ∉ B := by
    rcases hx : x.1 with _ | w
    · exfalso; exact hnot (by
        have hne_c : none ≠ c := by simpa [hx] using x.2
        have hxeq : x = ⟨none, by simpa using hne_c⟩ := Subtype.ext hx
        rw [hxeq]; exact hnone_reach hne_c)
    · by_cases hwB : w ∈ B
      · exfalso; exact hnot (by
          have hne_c : some w ≠ c := by simpa [hx] using x.2
          have hxeq : x = ⟨some w, by simpa using hne_c⟩ := Subtype.ext hx
          rw [hxeq]; exact hB_reach w hwB hne_c)
      · exact ⟨w, rfl, hwB⟩
  obtain ⟨w, hxw, hw_notB⟩ := hx_w
  -- `some w` and `some b₀` are NOT adjacent in `wheelExtend Q B` (else `x` reaches `base` in 1
  -- step!).
  have hne_wb : w ≠ b₀ := fun h ↦ hw_notB (h ▸ hb₀B)
  have hnadj : ¬ Q.Adj w b₀ := fun hadj ↦ hnot (by
    have hadj' : ((wheelExtend Q B).induce ({c}ᶜ : Set (Option V))).Adj x base := by
      change (wheelExtend Q B).Adj x.1 (some b₀)
      rw [hxw]; exact ⟨hne_wb, Or.inl hadj⟩
    exact hadj'.reachable)
  -- Either `some w` and `some b₀` are disconnected in `wheelExtend Q B` (contradicting
  -- `isWagnerPlanar_addEdge_disconnected`), or `c` is a cut-vertex separating `some w` from
  -- `some b₀` (contradicting `isWagnerPlanar_addEdge_cutVertex`)!
  by_cases hreachG : (wheelExtend Q B).Reachable (some w) (some b₀)
  · let A : Set (Option V) :=
      {y | ∃ hy : y ≠ c, ((wheelExtend Q B).induce ({c}ᶜ : Set (Option V))).Reachable
        ⟨y, by simpa using hy⟩ x}
    let K₂ : Set (Option V) := ({c}ᶜ : Set (Option V)) \ A
    have hwA : some w ∈ A := ⟨by rw [← hxw]; exact x.2, by
      have : (⟨some w, by rw [← hxw]; exact x.2⟩ : ({c}ᶜ : Set (Option V))) = x :=
        Subtype.ext hxw.symm
      rw [this]⟩
    have hbK : some b₀ ∈ K₂ := ⟨by simpa using hb₀_ne, fun ⟨_, hr⟩ ↦ hnot hr.symm⟩
    have hno : ∀ ⦃y z⦄, (wheelExtend Q B).Adj y z → y ∈ A → z ∈ K₂ → False := by
      rintro y z hyz ⟨hyc, hry⟩ ⟨hzc, hnzA⟩
      apply hnzA
      refine ⟨by simpa using hzc,
        (SimpleGraph.Adj.reachable (show ((wheelExtend Q B).induce ({c}ᶜ : Set (Option V))).Adj
        ⟨z, hzc⟩ ⟨y, by simpa using hyc⟩ from hyz.symm)).trans hry⟩
    -- Helper: any walk starting in a set `S ⊆ {c}ᶜ` closed under `{c}ᶜ`-edges and ending outside
    -- `S` hits a vertex `u ∈ S` adjacent to `c`.
    have hexit : ∀ {S : Set (Option V)} (hSc : c ∉ S)
        (hclosed : ∀ ⦃y z⦄, (wheelExtend Q B).Adj y z → y ∈ S → z ≠ c → z ∈ S)
        {y z : Option V} (p : (wheelExtend Q B).Walk y z),
        y ∈ S → z ∉ S → ∃ u ∈ S, (wheelExtend Q B).Adj c u := by
      intro S hSc hclosed y z p
      induction p with
      | nil => intro hy hz; exact (hz hy).elim
      | @cons y₁ y₂ _ h12 _ ih =>
        intro hy₁ hz
        by_cases hy₂c : y₂ = c
        · exact ⟨y₁, hy₁, hy₂c ▸ h12.symm⟩
        · exact ih (hclosed h12 hy₁ hy₂c) hz
    obtain ⟨p⟩ := hreachG
    obtain ⟨a, haA, hca⟩ := hexit (S := A) (fun ⟨h, _⟩ ↦ h rfl)
      (fun y z hyz ⟨hyc, hry⟩ hzc ↦
        ⟨hzc, (SimpleGraph.Adj.reachable
          (show ((wheelExtend Q B).induce ({c}ᶜ : Set (Option V))).Adj
            ⟨z, by simpa using hzc⟩ ⟨y, by simpa using hyc⟩ from hyz.symm)).trans hry⟩)
      p hwA hbK.2
    -- `a ≠ none`, so `a = some a₀`.
    have ha_ne_none : a ≠ none := by
      intro ha0; subst ha0
      obtain ⟨hnc, hr⟩ := haA
      exact hnot (hr.symm.trans (hnone_reach hnc))
    rcases ha_eq : a with _ | a₀
    · exact (ha_ne_none ha_eq).elim
    · rw [ha_eq] at haA hca
      -- `c ≠ none`, else `a₀ ∈ B` and `some a₀` reaches `base`, contradicting `haA`.
      have hc_ne_none : c ≠ none := by
        intro hc0; subst hc0
        have ha₀B : a₀ ∈ B := hca
        exact hnot (haA.2.symm.trans (hB_reach a₀ ha₀B haA.1))
      rcases hc_eq : c with _ | c₀
      · exact (hc_ne_none hc_eq).elim
      · -- Find `b₁ : V` with `some b₁ ∈ K₂` and `(wheelExtend Q B).Adj c (some b₁)`.
        have hex_b1 : ∃ b₁ : V, some b₁ ∈ K₂ ∧ (wheelExtend Q B).Adj c (some b₁) := by
          by_cases hc₀B : c₀ ∈ B
          · obtain ⟨ic, hic, rfl⟩ := List.getElem_of_mem hc₀B
            let b₁ := B[(ic + 1) % B.length]'(Nat.mod_lt _ (by omega))
            have hb₁B : b₁ ∈ B := List.getElem_mem _
            have hne_cb : B[ic]'hic ≠ b₁ := fun h ↦ by
              have hmod := (List.Nodup.getElem_inj_iff hmax.1.1).mp h
              by_cases hlt : ic + 1 < B.length
              · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
              · have hlen_eq : ic + 1 = B.length := by omega
                rw [hlen_eq, Nat.mod_self] at hmod; omega
            have hcb₁ : (wheelExtend Q B).Adj c (some b₁) := by
              rw [hc_eq]; exact ⟨hne_cb, Or.inr ⟨⟨ic, hic⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
            have hb₁_ne_c : some b₁ ≠ c := by
              rw [hc_eq]; exact fun h ↦ hne_cb (Option.some.inj h).symm
            refine ⟨b₁, ⟨by simpa using hb₁_ne_c, fun ⟨_, hr⟩ ↦
              hnot (hr.symm.trans (hB_reach b₁ hb₁B hb₁_ne_c))⟩, hcb₁⟩
          · obtain ⟨b, hbK, hcb⟩ := hexit (S := K₂) (fun ⟨h, _⟩ ↦ h rfl)
              (fun y z hyz hyK hzc ↦
                ⟨by simpa using hzc, fun hzA ↦ hno hyz.symm hzA hyK⟩)
              p.reverse hbK (fun hwK ↦ hwK.2 hwA)
            rcases hb_eq : b with _ | b₁
            · exfalso
              rw [hc_eq, hb_eq] at hcb
              exact hc₀B hcb
            · exact ⟨b₁, hb_eq ▸ hbK, hb_eq ▸ hcb⟩
        obtain ⟨b₁, hb₁K, hcb₁⟩ := hex_b1
        have hne_ab : a₀ ≠ b₁ := fun h ↦ hb₁K.2 (h ▸ haA)
        have hnadj_ab : ¬ Q.Adj a₀ b₁ := fun hq ↦
          hno (show (wheelExtend Q B).Adj (some a₀) (some b₁) from ⟨hne_ab, Or.inl hq⟩) haA hb₁K
        have hnot_ab : ¬ ((wheelExtend Q B).induce ({c}ᶜ : Set (Option V))).Reachable
            ⟨some a₀, hca.ne'⟩ ⟨some b₁, hcb₁.ne'⟩ := fun hr ↦
          hb₁K.2 ⟨hcb₁.ne', hr.symm.trans haA.2⟩
        apply hmax.2 hne_ab hnadj_ab
        rw [isOuterPlaneGraph_iff_wagner]
        refine ⟨hmax.1.1, ?_⟩
        rw [← wheelExtend_addEdgeGraph Q B hne_ab]
        exact isWagnerPlanar_addEdge_cutVertex hW hca hcb₁ hnot_ab
  · apply hmax.2 hne_wb hnadj
    rw [isOuterPlaneGraph_iff_wagner]
    refine ⟨hmax.1.1, ?_⟩
    rw [← wheelExtend_addEdgeGraph Q B hne_wb]
    exact isWagnerPlanar_addEdge_disconnected hW hreachG

/-- In a `2`-vertex-connected `wheelExtend Q B` with `3 ≤ B.length`, no `2`-cut contains
`none`. -/
lemma not_twoCut_none [Finite V] {Q : SimpleGraph V} {B : List V} (hnd : B.Nodup)
    (hB3 : 3 ≤ B.length) (h2 : (wheelExtend Q B).IsVertexConnected 2) (v : V) :
    ((wheelExtend Q B).induce ({none, some v}ᶜ : Set (Option V))).Connected := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hconn_v := ((isVertexConnected_two_iff_card _).mp h2).2 (some v)
  -- Pick `b₀ ∈ B` with `b₀ ≠ v` (exists since `|B| ≥ 3`).
  have hex_b0 : ∃ b₀ ∈ B, b₀ ≠ v := by
    by_cases h0 : B[0]'(by omega) = v
    · refine ⟨B[1]'(by omega), List.getElem_mem _, fun heq ↦ ?_⟩
      have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans h0.symm)
      omega
    · exact ⟨B[0]'(by omega), List.getElem_mem _, h0⟩
  obtain ⟨b₀, hb₀B, hb₀_ne⟩ := hex_b0
  let base : ({none, some v}ᶜ : Set (Option V)) := ⟨some b₀, by simp [hb₀_ne]⟩
  have hne : Nonempty ({none, some v}ᶜ : Set (Option V)) := ⟨base⟩
  suffices hreach : ∀ x : ({none, some v}ᶜ : Set (Option V)),
      ((wheelExtend Q B).induce ({none, some v}ᶜ : Set (Option V))).Reachable x base by
    exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩
  intro x
  -- Take a walk in `(wheelExtend Q B).induce ({some v}ᶜ)` from `x` to `some b₀`; prove by strong
  -- induction on walk length that any walk between non-`none` vertices lifts to `{none, some v}ᶜ`.
  have hx_ne : x.1 ≠ none ∧ x.1 ≠ some v :=
    ⟨fun h ↦ x.2 (by simp [h]), fun h ↦ x.2 (by simp [h])⟩
  obtain ⟨p⟩ := hconn_v.preconnected ⟨x.1, by simp [hx_ne.2]⟩ ⟨some b₀, by simp [hb₀_ne]⟩
  have hlift : ∀ (len : ℕ) {a b : ({some v}ᶜ : Set (Option V))}
      (q : ((wheelExtend Q B).induce ({some v}ᶜ : Set (Option V))).Walk a b),
      q.length ≤ len → (ha : a.1 ≠ none) → (hb : b.1 ≠ none) →
      ((wheelExtend Q B).induce ({none, some v}ᶜ : Set (Option V))).Reachable
        ⟨a.1, by simp [ha, show a.1 ≠ some v from a.2]⟩
        ⟨b.1, by simp [hb, show b.1 ≠ some v from b.2]⟩ := by
    intro len
    induction len with
    | zero =>
      intro a b q hlen ha _
      cases q with
      | nil => exact Reachable.refl _
      | cons _ _ => simp at hlen
    | succ len ih =>
      intro a b q hlen ha hb
      cases q with
      | nil => exact Reachable.refl _
      | @cons _ a₂ _ h12 q' =>
        by_cases ha₂ : a₂.1 = none
        · cases q' with
          | nil => exact (hb ha₂).elim
          | @cons _ a₃ _ h23 q'' =>
            have ha_B : ∃ u ∈ B, a.1 = some u := by
              rcases h : a.1 with _ | u
              · exact (ha h).elim
              · change (wheelExtend Q B).Adj a.1 a₂.1 at h12
                rw [h, ha₂] at h12; exact ⟨u, h12, rfl⟩
            have ha₃_B : ∃ w ∈ B, a₃.1 = some w := by
              rcases h : a₃.1 with _ | w
              · exfalso
                change (wheelExtend Q B).Adj a₂.1 a₃.1 at h23
                rw [ha₂, h] at h23; exact h23
              · change (wheelExtend Q B).Adj a₂.1 a₃.1 at h23
                rw [ha₂, h] at h23; exact ⟨w, h23, rfl⟩
            obtain ⟨u, huB, hu_eq⟩ := ha_B
            obtain ⟨w, hwB, hw_eq⟩ := ha₃_B
            have huv : some u ≠ some v := by rw [← hu_eq]; exact a.2
            have hwv : some w ≠ some v := by rw [← hw_eq]; exact a₃.2
            have hbridge := boundary_minus_one_connected (Q := Q) hnd hB3 (some v) huB hwB huv hwv
            have hbridge' : ((wheelExtend Q B).induce ({none, some v}ᶜ : Set (Option V))).Reachable
                ⟨a.1, by simp [ha, show a.1 ≠ some v from a.2]⟩
                ⟨a₃.1, by simp [show a₃.1 ≠ none by rw [hw_eq]; simp,
                  show a₃.1 ≠ some v from a₃.2]⟩ := by
              obtain ⟨r⟩ := hbridge
              let f : ((wheelExtend Q B).induce ({some v, none}ᶜ : Set (Option V))) →g
                  ((wheelExtend Q B).induce ({none, some v}ᶜ : Set (Option V))) :=
                ⟨fun z ↦ ⟨z.1, fun h ↦ z.2 (Or.symm h)⟩, fun h ↦ h⟩
              have hconv : ((wheelExtend Q B).induce ({none, some v}ᶜ : Set (Option V))).Reachable
                  ⟨some u, by simp [huv]⟩ ⟨some w, by simp [hwv]⟩ :=
                (r.map f).reachable
              convert hconv using 1 <;> exact Subtype.ext (by simp [hu_eq, hw_eq])
            have hlen'' : q''.length ≤ len := by simp at hlen; omega
            have hrest := ih q'' hlen'' (by rw [hw_eq]; simp) hb
            exact hbridge'.trans hrest
        · have hstep : ((wheelExtend Q B).induce ({none, some v}ᶜ : Set (Option V))).Adj
              ⟨a.1, by simp [ha, show a.1 ≠ some v from a.2]⟩
              ⟨a₂.1, by simp [ha₂, show a₂.1 ≠ some v from a₂.2]⟩ := h12
          have hlen' : q'.length ≤ len := by simp at hlen; omega
          exact hstep.reachable.trans (ih q' hlen' ha₂ hb)
  exact hlift p.length p le_rfl hx_ne.1 (by simp)

/-- In a `3`-vertex-connected edge-maximal outer-face plane graph `(Q, B)` (`|B| ≥ 3`), every face
of a `PlanarMap M` on `wheelExtend Q B` is a triangle (`(M.facePerm ^ 3) d = d`), and hence
`(wheelExtend Q B).edgeSet.ncard + 6 = 3 * (Nat.card V + 1)`. -/
theorem threeConnected_edgeMaximal_triangulated [Finite V]
    {Q : SimpleGraph V} {B : List V} (hmax : IsEdgeMaximalOuterPlane Q B) (_hB3 : 3 ≤ B.length)
    (h3 : (wheelExtend Q B).IsVertexConnected 3) (M : PlanarMap (wheelExtend Q B)) :
    (∀ d : (wheelExtend Q B).Dart, (M.facePerm ^ 3) d = d) ∧
      (wheelExtend Q B).edgeSet.ncard + 6 = 3 * (Nat.card V + 1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let G := wheelExtend Q B
  have h2 : G.IsVertexConnected 2 := by
    rw [isVertexConnected_iff] at h3 ⊢
    exact ⟨le_trans (by decide) h3.1, fun s hs ↦ h3.2 (lt_trans hs (by decide))⟩
  have hconn : G.Preconnected := (h2.connected (by decide)).preconnected
  -- Helper: adding a chord between two non-`none` vertices on the same face contradicts
  -- edge-maximality.
  have hno_chord : ∀ {a b : G.Dart}, M.SameFace a b → a.fst ≠ b.fst →
      a.fst ≠ none → b.fst ≠ none → G.Adj a.fst b.fst := by
    intro a b hsf hne ha hb
    by_contra hnadj
    rcases ha_eq : a.fst with _ | u
    · exact ha ha_eq
    · rcases hb_eq : b.fst with _ | v
      · exact hb hb_eq
      · have huv : u ≠ v := fun h ↦ hne (ha_eq.trans ((congrArg some h).trans hb_eq.symm))
        have hnQ : ¬ Q.Adj u v := fun hq ↦ hnadj (by rw [ha_eq, hb_eq]; exact ⟨huv, Or.inl hq⟩)
        let M' := M.addChord hsf hne hnadj
        have hconn' : (addEdgeGraph G a.fst b.fst).Preconnected := fun x y ↦ by
          obtain ⟨p⟩ := hconn x y
          exact p.map (Hom.ofLE (le_addEdgeGraph G a.fst b.fst)) |>.reachable
        have hW' : (addEdgeGraph G a.fst b.fst).IsWagnerPlanar := M'.isWagnerPlanar hconn'
        rw [ha_eq, hb_eq, wheelExtend_addEdgeGraph Q B huv] at hW'
        exact hmax.2 huv hnQ ((isOuterPlaneGraph_iff_wagner _ _).mpr ⟨hmax.1.1, hW'⟩)
  -- Helper: in a `3`-vertex-connected planar map `M`, no face of length `m ≥ 4` can have an
  -- internal chord between `v_i` and `v_j` (non-consecutive on the face), else `splitAlongChord`
  -- exhibits a `2`-cut!
  have hno_split : ∀ {d₀ : G.Dart} {m : ℕ}
      (hm4 : 4 ≤ m) (hper : (M.facePerm ^ m) d₀ = d₀)
      (hdart_inj : ∀ i j : ℕ, i < m → j < m → (M.facePerm ^ i) d₀ = (M.facePerm ^ j) d₀ → i = j)
      (hv_inj : Function.Injective (fun i : Fin m ↦ ((M.facePerm ^ i.1) d₀).fst))
      (hsf_all : ∀ d : G.Dart, M.SameFace d₀ d ↔ ∃ i : Fin m, (M.facePerm ^ i.1) d₀ = d)
      (i j : Fin m) (hnot_adj_idx : (i.1 + 1) % m ≠ j.1 ∧ (j.1 + 1) % m ≠ i.1 ∧ i ≠ j),
      ¬ G.Adj ((M.facePerm ^ i.1) d₀).fst ((M.facePerm ^ j.1) d₀).fst := by
    intro d₀ m hm4 hper hdart_inj hv_inj hsf_all i j ⟨hni1, hnj1, hij⟩ hadj
    let b_u : G.Dart := (M.facePerm ^ i.1) d₀
    let b_w : G.Dart := (M.facePerm ^ j.1) d₀
    let e : G.Dart := ⟨(b_u.fst, b_w.fst), hadj⟩
    have hsf_uw : M.SameFace b_u b_w :=
      ((hsf_all b_u).mpr ⟨i, rfl⟩).symm.trans ((hsf_all b_w).mpr ⟨j, rfl⟩)
    -- Show `¬ M.SameFace b_u e` and `¬ M.SameFace b_u e.symm`!
    have hnot_e : ¬ M.SameFace b_u e := by
      intro hse
      have h0e : M.SameFace d₀ e := ((hsf_all b_u).mpr ⟨i, rfl⟩).trans hse
      obtain ⟨k, hk⟩ := (hsf_all e).mp h0e
      have hki : k = i := hv_inj (by dsimp only; rw [hk])
      subst k
      have hsnd_eq : b_u.snd = ((M.facePerm ^ ((i.1 + 1) % m)) d₀).fst := by
        have hstep : (M.facePerm ^ (i.1 + 1)) d₀ = M.facePerm b_u := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        have hmod : (M.facePerm ^ ((i.1 + 1) % m)) d₀ = (M.facePerm ^ (i.1 + 1)) d₀ := by
          by_cases hlt : i.1 + 1 < m
          · rw [Nat.mod_eq_of_lt hlt]
          · have heq : i.1 + 1 = m := by omega
            rw [heq, Nat.mod_self, pow_zero, hper]; rfl
        rw [hmod, hstep, M.facePerm_fst]
      have hbw_eq : b_w.fst = ((M.facePerm ^ ((i.1 + 1) % m)) d₀).fst := by
        have : e.snd = b_u.snd := congrArg (fun d : G.Dart ↦ d.snd) hk.symm
        exact this.trans hsnd_eq
      have hji := hv_inj (a₁ := j) (a₂ := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)
        (by simpa [b_w] using hbw_eq)
      exact hni1 (congrArg Fin.val hji.symm)
    have hnot_es : ¬ M.SameFace b_u e.symm := by
      intro hse
      have h0e : M.SameFace d₀ e.symm := ((hsf_all b_u).mpr ⟨i, rfl⟩).trans hse
      obtain ⟨k, hk⟩ := (hsf_all e.symm).mp h0e
      have hkj : k = j := hv_inj (by dsimp only; rw [hk]; rfl)
      subst k
      have hsnd_eq : b_w.snd = ((M.facePerm ^ ((j.1 + 1) % m)) d₀).fst := by
        have hstep : (M.facePerm ^ (j.1 + 1)) d₀ = M.facePerm b_w := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        have hmod : (M.facePerm ^ ((j.1 + 1) % m)) d₀ = (M.facePerm ^ (j.1 + 1)) d₀ := by
          by_cases hlt : j.1 + 1 < m
          · rw [Nat.mod_eq_of_lt hlt]
          · have heq : j.1 + 1 = m := by omega
            rw [heq, Nat.mod_self, pow_zero, hper]; rfl
        rw [hmod, hstep, M.facePerm_fst]
      have hbu_eq : b_u.fst = ((M.facePerm ^ ((j.1 + 1) % m)) d₀).fst := by
        have : e.symm.snd = b_w.snd := congrArg (fun d : G.Dart ↦ d.snd) hk.symm
        exact this.trans hsnd_eq
      have hij' := hv_inj (a₁ := i) (a₂ := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)
        (by simpa [b_u] using hbu_eq)
      exact hnj1 (congrArg Fin.val hij'.symm)
    obtain ⟨cs⟩ := PlanarMap.splitAlongChord h2 M hsf_uw (e := e) rfl rfl hnot_e hnot_es
    -- `{e.fst, e.snd}` separates `b_u.snd` from `b_w.snd`, contradicting `h3`!
    have hconn_pq := ((isVertexConnected_three_iff_pair G).mp h3).2 e.fst e.snd
    have hbu_not : b_u.snd ∉ ({e.fst, e.snd} : Set (Option V)) := by
      intro hm
      have h12 : b_u.snd ∈ cs.V₁ ∩ cs.V₂ := by rw [cs.inter_eq]; exact hm
      exact cs.bu_snd_mem.2 h12.2
    have hbw_not : b_w.snd ∉ ({e.fst, e.snd} : Set (Option V)) := by
      intro hm
      have h12 : b_w.snd ∈ cs.V₁ ∩ cs.V₂ := by rw [cs.inter_eq]; exact hm
      exact cs.bw_snd_mem.2 h12.1
    obtain ⟨p⟩ := hconn_pq.preconnected ⟨b_u.snd, hbu_not⟩ ⟨b_w.snd, hbw_not⟩
    have hstay : ∀ {x y : ({e.fst, e.snd}ᶜ : Set (Option V))}
        (q : (G.induce ({e.fst, e.snd}ᶜ : Set (Option V))).Walk x y),
        x.1 ∈ cs.V₁ → y.1 ∈ cs.V₁ := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x₁ x₂ _ h12 _ ih =>
        intro hx₁
        apply ih
        rcases cs.adj_subset h12 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exfalso
          have h12' : x₁.1 ∈ cs.V₁ ∩ cs.V₂ := ⟨hx₁, h1⟩
          rw [cs.inter_eq] at h12'
          exact x₁.2 h12'
    exact cs.bw_snd_mem.2 (hstay p cs.bu_snd_mem.1)
  -- Step 1: Prove every face has length 3 (`(M.facePerm ^ 3) d = d`).
  have htri : ∀ d : G.Dart, (M.facePerm ^ 3) d = d := by
    intro d₀
    by_contra hne3
    obtain ⟨m, hm3, hper, hdart_inj, hv_inj, _, hsf_all⟩ := M.exists_faceCycle_enum h2 d₀
    have hm4 : 4 ≤ m := by
      by_contra hlt
      have hm_eq : m = 3 := by omega
      subst hm_eq
      exact hne3 hper
    -- Check whether `none` lies on this face!
    by_cases hnone : ∃ r : Fin m, ((M.facePerm ^ r.1) d₀).fst = none
    · obtain ⟨r, hr⟩ := hnone
      let i : Fin m := ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      let j : Fin m := ⟨(r.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hi_ne_r : i ≠ r := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp [i] at hval
        by_cases hlt : r.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have hrm : r.1 + 1 = m := by omega
          rw [hrm, Nat.mod_self] at hval; omega
      have hj_ne_r : j ≠ r := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp [j] at hval
        by_cases h0 : r.1 = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
        · rw [show r.1 + m - 1 = (r.1 - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hval; omega
      have hne_i : ((M.facePerm ^ i.1) d₀).fst ≠ none := fun h ↦
        hi_ne_r (hv_inj (h.trans hr.symm))
      have hne_j : ((M.facePerm ^ j.1) d₀).fst ≠ none := fun h ↦
        hj_ne_r (hv_inj (h.trans hr.symm))
      have hnot_idx : (i.1 + 1) % m ≠ j.1 ∧ (j.1 + 1) % m ≠ i.1 ∧ i ≠ j := by
        have hri : i.1 = (r.1 + 1) % m := rfl
        have hrj : j.1 = (r.1 + m - 1) % m := rfl
        have hi1 : (i.1 + 1) % m = (r.1 + 2) % m := by
          rw [hri, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        have hj1 : (j.1 + 1) % m = r.1 := by
          rw [hrj]
          by_cases h0 : r.1 = 0
          · have h1 : (r.1 + m - 1) % m = m - 1 := by
              rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self, h0]
          · have h1 : (r.1 + m - 1) % m = r.1 - 1 := by
              rw [show r.1 + m - 1 = (r.1 - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, show r.1 - 1 + 1 = r.1 by omega, Nat.mod_eq_of_lt r.2]
        refine ⟨?_, ?_, ?_⟩
        · rw [hi1, hrj]; intro h
          by_cases h0 : r.1 = 0
          · have h1 : (r.1 + 2) % m = 2 := by rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
            have h2 : (r.1 + m - 1) % m = m - 1 := by
              rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
          · have h2 : (r.1 + m - 1) % m = r.1 - 1 := by
              rw [show r.1 + m - 1 = (r.1 - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h2] at h
            by_cases hlt2 : r.1 + 2 < m
            · rw [Nat.mod_eq_of_lt hlt2] at h; omega
            · rw [show r.1 + 2 = (r.1 + 2 - m) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at h; omega
        · rw [hj1]; exact fun h ↦ hi_ne_r (Fin.ext h.symm)
        · intro heq; have hval := congrArg Fin.val heq
          rw [hri, hrj] at hval
          by_cases h0 : r.1 = 0
          · have h1 : (r.1 + 1) % m = 1 := by rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
            have h2 : (r.1 + m - 1) % m = m - 1 := by
              rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
          · have h2 : (r.1 + m - 1) % m = r.1 - 1 := by
              rw [show r.1 + m - 1 = (r.1 - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h2] at hval
            by_cases hlt1 : r.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hlt1] at hval; omega
            · have hrm : r.1 + 1 = m := by omega
              rw [hrm, Nat.mod_self] at hval; omega
      have hsf_ij : M.SameFace ((M.facePerm ^ i.1) d₀) ((M.facePerm ^ j.1) d₀) :=
        ((hsf_all _).mpr ⟨i, rfl⟩).symm.trans ((hsf_all _).mpr ⟨j, rfl⟩)
      have hadj := hno_chord hsf_ij (hv_inj.ne hnot_idx.2.2) hne_i hne_j
      exact hno_split hm4 hper hdart_inj hv_inj hsf_all i j hnot_idx hadj
    · -- `none` does not lie on this face: `v_0` and `v_2` are both non-`none` and non-consecutive!
      push Not at hnone
      let i : Fin m := ⟨0, by omega⟩
      let j : Fin m := ⟨2, by omega⟩
      have hsf_ij : M.SameFace ((M.facePerm ^ i.1) d₀) ((M.facePerm ^ j.1) d₀) :=
        ((hsf_all _).mpr ⟨i, rfl⟩).symm.trans ((hsf_all _).mpr ⟨j, rfl⟩)
      have hnot_idx : (i.1 + 1) % m ≠ j.1 ∧ (j.1 + 1) % m ≠ i.1 ∧ i ≠ j := by
        refine ⟨?_, ?_, fun h ↦ by have := congrArg Fin.val h; dsimp [i, j] at this; omega⟩
        · dsimp [i, j]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · dsimp [i, j]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hadj := hno_chord hsf_ij (hv_inj.ne hnot_idx.2.2) (hnone i) (hnone j)
      exact hno_split hm4 hper hdart_inj hv_inj hsf_all i j hnot_idx hadj
  -- Step 2: Deduce `G.edgeSet.ncard + 6 = 3 * (Nat.card V + 1)` from
  -- `M.toPlanarRotation.euler_formula`!
  refine ⟨htri, ?_⟩
  let P := M.toPlanarRotation
  have hnoiso : ∀ v : Option V, ∃ w : Option V, G.Adj v w := fun v ↦ by
    have hdeg := h2.two_le_degree_of_two v
    exact (G.degree_pos_iff_exists_adj v).mp (by omega)
  have heuler := P.euler_formula hnoiso
  -- `P.facePerm` and `M.facePerm` are conjugate by `Dart.symm`:
  -- `(P.facePerm ^ k) d = ((M.facePerm ^ k) d.symm).symm`.
  have hconj : ∀ (k : ℕ) (d : G.Dart), (P.facePerm ^ k) d = ((M.facePerm ^ k) d.symm).symm := by
    intro k
    induction k with
    | zero => intro d; simp
    | succ k ih =>
      intro d
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      simp only [PlanarRotation.facePerm_apply, PlanarMap.facePerm_apply]
      rfl
  have hPtri : ∀ d : G.Dart, (P.facePerm ^ 3) d = d := fun d ↦ by
    rw [hconj, htri, SimpleGraph.Dart.symm_symm]
  have hmin3 : ∀ d : G.Dart, Function.minimalPeriod P.facePerm d = 3 := by
    intro d
    obtain ⟨m, hm3, _, hdart_inj, _, _, _⟩ := M.exists_faceCycle_enum h2 d.symm
    have hle : Function.minimalPeriod P.facePerm d ≤ 3 :=
      Function.IsPeriodicPt.minimalPeriod_le (by omega)
        (by
          simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hPtri d)
    have hge : 3 ≤ Function.minimalPeriod P.facePerm d := by
      have hpos : 0 < Function.minimalPeriod P.facePerm d :=
        Function.minimalPeriod_pos_of_mem_periodicPts (P.facePerm.injective.mem_periodicPts d)
      by_contra hlt
      have hlt_m : Function.minimalPeriod P.facePerm d < m := by omega
      have h1 : (P.facePerm ^ Function.minimalPeriod P.facePerm d) d = d := by
        simpa only [Equiv.Perm.coe_pow] using Function.iterate_minimalPeriod (f :=
          P.facePerm) (x := d)
      rw [hconj] at h1
      have h2' : (M.facePerm ^ Function.minimalPeriod P.facePerm d) d.symm =
          (M.facePerm ^ 0) d.symm := by
        have := congrArg SimpleGraph.Dart.symm h1
        simpa only [SimpleGraph.Dart.symm_symm, pow_zero, Equiv.Perm.coe_one, id_eq] using this
      have := hdart_inj _ 0 hlt_m (by omega) h2'
      omega
    omega
  have h3F_le : 3 * TauCeti.orbitCount P.facePerm ≤ 2 * G.edgeSet.ncard :=
    P.face_bound_of_min_len 3 (fun d ↦ (hmin3 d).ge)
  have h2E_le : 2 * G.edgeSet.ncard ≤ 3 * TauCeti.orbitCount P.facePerm := by
    let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid P.facePerm)) := Fintype.ofFinite _
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (Equiv.Perm.SameCycle.setoid P.facePerm)) (s := Finset.univ) (t :=
        Finset.univ)
      fun _ _ ↦ Finset.mem_univ _
    have hle : ∑ q : Quotient (Equiv.Perm.SameCycle.setoid P.facePerm),
          (Finset.univ.filter fun d : G.Dart ↦
            Quotient.mk (Equiv.Perm.SameCycle.setoid P.facePerm) d = q).card ≤
        ∑ _q : Quotient (Equiv.Perm.SameCycle.setoid P.facePerm), 3 := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      let img : Finset G.Dart := Finset.univ.image fun i : Fin 3 ↦ (P.facePerm ^ i.1) d
      have hsub : (Finset.univ.filter fun x : G.Dart ↦
          Quotient.mk (Equiv.Perm.SameCycle.setoid P.facePerm) x = ⟦d⟧) ⊆ img := by
        intro x hx
        have hsc : P.facePerm.SameCycle d x := (Quotient.exact (Finset.mem_filter.mp hx).2).symm
        obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
        refine Finset.mem_image.mpr ⟨⟨k % 3, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
        have hpow_mod : ∀ n : ℕ, (P.facePerm ^ (3 * n + k % 3)) d = (P.facePerm ^ (k % 3)) d := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [show 3 * (n + 1) + k % 3 = 3 + (3 * n + k % 3) by ring, pow_add,
              Equiv.Perm.mul_apply, ihn, hPtri]
        have hk_eq : 3 * (k / 3) + k % 3 = k := Nat.div_add_mod k 3
        change (P.facePerm ^ (k % 3)) d = (P.facePerm ^ k) d
        conv_rhs => rw [← hk_eq]
        exact (hpow_mod (k / 3)).symm
      calc _ ≤ img.card := Finset.card_le_card hsub
        _ ≤ 3 := Finset.card_image_le.trans (by simp)
    rw [← hsum, Finset.card_univ, G.dart_card_eq_twice_card_edges, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at hle
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  have hF_eq : 3 * TauCeti.orbitCount P.facePerm = 2 * (wheelExtend Q B).edgeSet.ncard :=
    le_antisymm h3F_le h2E_le
  have hcardOpt : Fintype.card (Option V) = Nat.card V + 1 := by
    rw [Fintype.card_option, Nat.card_eq_fintype_card]
  omega

end MaximalSimpleRing

/-! ### 3. Boundary-Vertex Contraction -/

section BoundaryContraction

/-- Exact outer-face boundary-vertex contraction preserves `IsOuterPlaneGraph`:
contracting a boundary vertex `u = B[i]` into its cyclic successor `u⁺ = B[(i+1)%k]` (`k ≥ 3`)
in `(Q, B)` yields an outer-face plane graph on `{v // v ≠ u}` with boundary `B.erase u` (having
edge `(u⁻, u⁺)` added). -/
lemma contractBoundaryVertex_isOuterPlaneGraph {V : Type*} [Finite V] [DecidableEq V]
    {Q : SimpleGraph V} {B : List V} (hpl : IsOuterPlaneGraph Q B) (hB3 : 3 ≤ B.length)
    (i : Fin B.length) :
    let u := B[i]
    let uPrev := B[(i.1 + B.length - 1) % B.length]'(Nat.mod_lt _ (by omega))
    let uNext := B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by omega))
    let V' := {v : V // v ≠ u}
    let P_hat : SimpleGraph V' := (addEdgeGraph Q uPrev uNext).induce {v : V | v ≠ u}
    let B' : List V' := (B.erase u).pmap (fun v hv ↦ ⟨v, hv⟩)
      (fun v hv hvu ↦ by
        rw [hvu] at hv
        have hpos : 0 < (B.erase u).count u := List.count_pos_iff.mpr hv
        have hle1 : B.count u ≤ 1 := List.nodup_iff_count_le_one.mp hpl.1 u
        rw [List.count_erase_self] at hpos
        omega)
    IsOuterPlaneGraph P_hat B' := by
  classical
  intro u uPrev uNext V' P_hat B'
  have hu_ne_prev : u ≠ uPrev := fun h ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hpl.1).mp h
    by_cases h0 : i.1 = 0
    · simp [h0, Nat.mod_eq_of_lt (by omega : B.length - 1 < B.length)] at hidx; omega
    · rw [show i.1 + B.length - 1 = (i.1 - 1) + B.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hidx; omega
  have hu_ne_next : u ≠ uNext := fun h ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hpl.1).mp h
    by_cases hlast : i.1 + 1 < B.length
    · rw [Nat.mod_eq_of_lt hlast] at hidx; omega
    · have hlen_eq : i.1 + 1 = B.length := by omega
      rw [hlen_eq, Nat.mod_self] at hidx; omega
  have hprev_ne_next : uPrev ≠ uNext := fun h ↦ by
    have hidx := (List.Nodup.getElem_inj_iff hpl.1).mp h
    by_cases h0 : i.1 = 0
    · have h1 : (i.1 + B.length - 1) % B.length = B.length - 1 := by
        rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.1 + 1) % B.length = 1 := by
        rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (i.1 + B.length - 1) % B.length = i.1 - 1 := by
        rw [show i.1 + B.length - 1 = (i.1 - 1) + B.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hidx
      by_cases hlast : i.1 + 1 < B.length
      · rw [Nat.mod_eq_of_lt hlast] at hidx; omega
      · have hlen_eq : i.1 + 1 = B.length := by omega
        rw [hlen_eq, Nat.mod_self] at hidx; omega
  have hnd' : B'.Nodup :=
    (hpl.1.erase u).pmap fun _ _ _ _ h ↦ congrArg Subtype.val h
  rw [isOuterPlaneGraph_iff_wagner] at hpl ⊢
  refine ⟨hnd', ?_⟩
  -- Build a minor model `M : Option V' → Set (Option V)` of `wheelExtend P_hat B'` in `wheelExtend
  -- Q B` by contracting `(some uNext, some u)` into `some uNext`!
  let M : Option V' → Set (Option V) := fun x ↦ match x with
    | none => {none}
    | some v => if v.1 = uNext then {some uNext, some u} else {some v.1}
  have hB'_mem : ∀ v : V', v ∈ B' ↔ v.1 ∈ B := fun v ↦ by
    constructor
    · intro hv
      rw [List.mem_pmap] at hv
      obtain ⟨w, hw, hwv⟩ := hv
      rw [← congrArg Subtype.val hwv]
      exact List.mem_of_mem_erase hw
    · intro hv
      rw [List.mem_pmap]
      exact ⟨v.1, (List.mem_erase_of_ne v.2).mpr hv, rfl⟩
  -- Helper: any cyclic-adjacent pair in `B'` is either cyclic-adjacent in `B` or `{uPrev, uNext}`!
  have hcyc_B' : ∀ {a b : V'}, CyclicAdjacent B' a b →
      CyclicAdjacent B a.1 b.1 ∨ (a.1 = uPrev ∧ b.1 = uNext) ∨ (a.1 = uNext ∧ b.1 = uPrev) := by
    have hmap : B'.map Subtype.val = B.erase u := by
      simp [B', List.map_pmap]
    have herase_eq : B.erase u = B.take i.1 ++ B.drop (i.1 + 1) := by
      have hsplit := (List.take_append_drop i.1 B).symm
      have hdrop : B.drop i.1 = u :: B.drop (i.1 + 1) := by
        rw [List.drop_eq_getElem_cons i.2]; rfl
      rw [hdrop] at hsplit
      have hu_not_take : u ∉ B.take i.1 := by
        intro hm
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
        rw [List.length_take, min_eq_left (by omega)] at hj
        rw [List.getElem_take] at hjeq
        have := (List.Nodup.getElem_inj_iff hpl.1).mp hjeq
        omega
      conv_lhs => rw [hsplit]
      rw [List.erase_append_right _ hu_not_take, List.erase_cons_head]
    have hlen' : B'.length = B.length - 1 := by
      have hu_mem : u ∈ B := List.getElem_mem i.2
      rw [← List.length_map (f := Subtype.val), hmap, List.length_erase_of_mem hu_mem]
    have hget' : ∀ (j : ℕ) (hj : j < B'.length),
        (B'[j]'hj).1 = if j < i.1 then B[j]'(by omega) else B[j + 1]'(by omega) := by
      intro j hj
      have hj_er : j < (B.erase u).length := by rw [← hmap, List.length_map]; exact hj
      have h1 : (B'[j]'hj).1 = (B.erase u)[j]'hj_er := by
        rw [← List.getElem_map (f := Subtype.val) (i := j) (h := by rw [List.length_map]; exact hj)]
        exact List.getElem_of_eq hmap (by rw [List.length_map]; exact hj)
      rw [h1]
      have hlt : j < (B.take i.1 ++ B.drop (i.1 + 1)).length := by
        rw [← herase_eq]; exact hj_er
      have h2 : (B.erase u)[j]'hj_er = (B.take i.1 ++ B.drop (i.1 + 1))[j]'hlt :=
        List.getElem_of_eq herase_eq hj_er
      rw [h2]
      by_cases hji : j < i.1
      · have hlt_t : j < (B.take i.1).length := by
          rw [List.length_take, min_eq_left (by omega)]; exact hji
        simp only [List.getElem_append_left hlt_t, List.getElem_take, hji, ↓reduceIte]
      · have hge_t : (B.take i.1).length ≤ j := by
          rw [List.length_take, min_eq_left (by omega)]; omega
        simp only [List.getElem_append_right hge_t, List.getElem_drop, hji, ↓reduceIte]
        congr 1
        rw [List.length_take, min_eq_left (by omega)]; omega
    -- Check `B'[j]` and `B'[(j+1) % B'.length]` for any `j : Fin B'.length`!
    have hstep : ∀ j : Fin B'.length,
        let a := B'[j]
        let b := B'[(j.1 + 1) % B'.length]'(Nat.mod_lt _ (Fin.pos j))
        CyclicAdjacent B a.1 b.1 ∨ (a.1 = uPrev ∧ b.1 = uNext) := by
      intro j
      dsimp only
      set j2 := (j.1 + 1) % B'.length
      have hj2 : j2 < B'.length := Nat.mod_lt _ (Fin.pos j)
      rw [Fin.getElem_fin, hget' j.1 j.2, hget' j2 hj2]
      by_cases hlast : j.1 + 1 < B'.length
      · have hj2_eq : j2 = j.1 + 1 := Nat.mod_eq_of_lt hlast
        simp only [hj2_eq]
        by_cases hj1 : j.1 + 1 < i.1
        · have hj0 : j.1 < i.1 := by omega
          simp only [hj0, hj1, ↓reduceIte]
          left; refine ⟨⟨j.1, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩
          simp only [Fin.getElem_fin]; congr 1; exact Nat.mod_eq_of_lt (by omega)
        · by_cases hj0 : j.1 < i.1
          · have hji : j.1 + 1 = i.1 := by omega
            simp only [hj0, hj1, ↓reduceIte]
            right
            have hp : (i.1 + B.length - 1) % B.length = j.1 := by
              rw [show i.1 + B.length - 1 = j.1 + B.length by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            have hn : (i.1 + 1) % B.length = j.1 + 1 + 1 := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            exact ⟨by simp [uPrev, hp], by simp [uNext, hn]⟩
          · simp only [hj0, hj1, ↓reduceIte]
            left; refine ⟨⟨j.1 + 1, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩
            simp only [Fin.getElem_fin]; congr 1; exact Nat.mod_eq_of_lt (by omega)
      · have hj_eq : j.1 = B.length - 2 := by omega
        have hj2_eq : j2 = 0 := by
          have : j.1 + 1 = B'.length := by omega
          simp [j2, this]
        simp only [hj2_eq]
        by_cases hi0 : i.1 = 0
        · simp only [show ¬ j.1 < i.1 by omega, show ¬ 0 < i.1 by omega, ↓reduceIte]
          right
          have hp : (i.1 + B.length - 1) % B.length = j.1 + 1 := by
            rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          have hn : (i.1 + 1) % B.length = 1 := by
            rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
          exact ⟨by simp [uPrev, hp], by simp [uNext, hn]⟩
        · by_cases hilast : i.1 = B.length - 1
          · simp only [show j.1 < i.1 by omega, show 0 < i.1 by omega, ↓reduceIte]
            right
            have hp : (i.1 + B.length - 1) % B.length = j.1 := by
              rw [show i.1 + B.length - 1 = (B.length - 2) + B.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            have hn : (i.1 + 1) % B.length = 0 := by
              rw [show i.1 + 1 = B.length by omega, Nat.mod_self]
            exact ⟨by simp [uPrev, hp], by simp [uNext, hn]⟩
          · simp only [show ¬ j.1 < i.1 by omega, show 0 < i.1 by omega, ↓reduceIte]
            left; refine ⟨⟨B.length - 1, by omega⟩, Or.inl ⟨?_, ?_⟩⟩
            · simp only [Fin.getElem_fin]; congr 1; omega
            · simp only [Fin.getElem_fin]; congr 1
              rw [show B.length - 1 + 1 = B.length by omega, Nat.mod_self]
    rintro a b ⟨j, h1 | h2⟩
    · rcases h1 with ⟨rfl, rfl⟩
      rcases hstep j with hc | hp
      · exact Or.inl hc
      · exact Or.inr (Or.inl hp)
    · rcases h2 with ⟨rfl, rfl⟩
      rcases hstep j with hc | hp
      · exact Or.inl (cyclicAdjacent_symm hc)
      · exact Or.inr (Or.inr ⟨hp.2, hp.1⟩)
  have hM : IsMinorModel (wheelExtend P_hat B') (wheelExtend Q B) M := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (_ | v)
      · exact ⟨none, rfl⟩
      · dsimp only [M]; split_ifs
        · exact ⟨some uNext, Or.inl rfl⟩
        · exact ⟨some v.1, rfl⟩
    · rintro (_ | v)
      · have : Nonempty (M none) := ⟨⟨none, rfl⟩⟩
        refine ⟨fun x y ↦ ?_⟩
        have hxy : x = y := Subtype.ext
          ((Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm)
        rw [hxy]
      · by_cases hv : v.1 = uNext
        · have hMv : M (some v) = {some uNext, some u} := by simp [M, hv]
          rw [hMv]
          have hadj : (wheelExtend Q B).Adj (some uNext) (some u) :=
            ⟨hu_ne_next.symm, Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩
          have : Nonempty ({some uNext, some u} : Set (Option V)) := ⟨⟨some uNext, Or.inl rfl⟩⟩
          refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact Reachable.refl _
          · exact SimpleGraph.Adj.reachable hadj
          · exact SimpleGraph.Adj.reachable hadj.symm
          · exact Reachable.refl _
        · have hMv : M (some v) = {some v.1} := by simp [M, hv]
          rw [hMv]
          have : Nonempty ({some v.1} : Set (Option V)) := ⟨⟨some v.1, rfl⟩⟩
          refine ⟨fun x y ↦ ?_⟩
          have hxy : x = y := Subtype.ext
            ((Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm)
          rw [hxy]
    · rintro (_ | a) (_ | b) hab
      · exact (hab rfl).elim
      · rw [Set.disjoint_left]; intro z hz1 hz2
        rw [Set.mem_singleton_iff.mp hz1] at hz2
        dsimp only [M] at hz2; split_ifs at hz2 <;> simp at hz2
      · rw [Set.disjoint_left]; intro z hz1 hz2
        rw [Set.mem_singleton_iff.mp hz2] at hz1
        dsimp only [M] at hz1; split_ifs at hz1 <;> simp at hz1
      · have hne : a.1 ≠ b.1 := fun h ↦ hab (congrArg some (Subtype.ext h))
        rw [Set.disjoint_left]; intro z hz1 hz2
        dsimp only [M] at hz1 hz2
        split_ifs at hz1 hz2 with ha hb hb
        · exact hne (ha.trans hb.symm)
        · rcases hz1 with rfl | rfl
          · exact hb (Option.some.inj (Set.mem_singleton_iff.mp hz2).symm)
          · exact b.2 (Option.some.inj (Set.mem_singleton_iff.mp hz2).symm)
        · rcases hz2 with rfl | rfl
          · exact ha (Option.some.inj (Set.mem_singleton_iff.mp hz1).symm)
          · exact a.2 (Option.some.inj (Set.mem_singleton_iff.mp hz1).symm)
        · exact hne (Option.some.inj
            ((Set.mem_singleton_iff.mp hz1).symm.trans (Set.mem_singleton_iff.mp hz2)))
    · rintro (_ | a) (_ | b) hab
      · exact hab.elim
      · have hbB : b.1 ∈ B := (hB'_mem b).mp hab
        refine ⟨none, rfl, some b.1, ?_, hbB⟩
        dsimp only [M]; split_ifs with hb
        · exact Or.inl (congrArg some hb)
        · rfl
      · have haB : a.1 ∈ B := (hB'_mem a).mp hab
        refine ⟨some a.1, ?_, none, rfl, haB⟩
        dsimp only [M]; split_ifs with ha
        · exact Or.inl (congrArg some ha)
        · rfl
      · have hab_ne : a.1 ≠ b.1 := fun h ↦ hab.1 (Subtype.ext h)
        have hmem_self : ∀ x : V', some x.1 ∈ M (some x) := fun x ↦ by
          dsimp only [M]; split_ifs with hx
          · exact Or.inl (congrArg some hx)
          · rfl
        have huprev_u : (wheelExtend Q B).Adj (some uPrev) (some u) := by
          refine ⟨hu_ne_prev.symm, Or.inr ⟨⟨(i.1 +
            B.length - 1) % B.length, Nat.mod_lt _ (by omega)⟩,
            Or.inl ⟨rfl, ?_⟩⟩⟩
          congr 1; apply Fin.ext; dsimp only
          by_cases h0 : i.1 = 0
          · have h1 : (i.1 + B.length - 1) % B.length = B.length - 1 := by
              rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show B.length - 1 + 1 = B.length by omega, Nat.mod_self, h0]
          · have h1 : (i.1 + B.length - 1) % B.length = i.1 - 1 := by
              rw [show i.1 + B.length - 1 = (i.1 - 1) + B.length by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
        rcases hab.2 with hP | hcyc
        · simp only [P_hat, SimpleGraph.induce_adj, addEdgeGraph_adj] at hP
          rcases hP with hQ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ⟨some a.1, hmem_self a, some b.1, hmem_self b, ⟨hab_ne, Or.inl hQ⟩⟩
          · refine ⟨some uPrev, h1 ▸ hmem_self a, some u, ?_, huprev_u⟩
            simp only [M, h2, ↓reduceIte]; exact Or.inr rfl
          · refine ⟨some u, ?_, some uPrev, h2 ▸ hmem_self b, huprev_u.symm⟩
            simp only [M, h1, ↓reduceIte]; exact Or.inr rfl
        · rcases hcyc_B' hcyc with hB | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨some a.1, hmem_self a, some b.1, hmem_self b, ⟨hab_ne, Or.inr hB⟩⟩
          · refine ⟨some uPrev, h1 ▸ hmem_self a, some u, ?_, huprev_u⟩
            simp only [M, h2, ↓reduceIte]; exact Or.inr rfl
          · refine ⟨some u, ?_, some uPrev, h2 ▸ hmem_self b, huprev_u.symm⟩
            simp only [M, h1, ↓reduceIte]; exact Or.inr rfl
  have hmin : IsMinor (wheelExtend P_hat B') (wheelExtend Q B) := ⟨M, hM⟩
  exact ⟨fun h5 ↦ hpl.2.1 (h5.trans hmin), fun h33 ↦ hpl.2.2 (h33.trans hmin)⟩

end BoundaryContraction

end Papers.arxiv_2108_12879
