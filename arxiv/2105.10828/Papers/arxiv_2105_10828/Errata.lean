module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoon H. Boode, "Three new decompositions
   of graphs based on a vertex-removing synchronised graph product", arXiv:2105.10828,
   https://arxiv.org/abs/2105.10828. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10828.ThreeCutDecompositions
public import Papers.arxiv_2105_10828.BipartiteDecomp

/-!
# Counterexamples for Cut, Slice-Hypergraph, and Phantom/Edgeless Hypotheses

This module collects compiling Lean 4 counterexamples on genuine `LabelledDigraph` and
`BipartiteMatrixGraph` carriers satisfying every standing assumption of `arXiv:2105.10828`:
- `thm1_vrsp_counterexample`: Theorem 1 fails under full `vrsp` when
  `G.sinks ⊆ Y` is omitted (`vrspIn` holds while `vrsp` deletes sink `1 ∈ X`);
- `thm2_vrsp_counterexample`: Theorem 2 fails under full `vrsp` when
  `G.sinks ⊆ X₂` is omitted (`vrspIn` holds while `vrsp` deletes sink `1 ∈ X₁`);
- `sec5_req4_disjoint_impossible` and `sec5_req4_counterexample`: Requirements 4 and 6
  (lines 1733, 1735) are unsatisfiable on disjoint vertex bipartitions, whereas
  `SliceFiberConnected` holds on the intended slice hypergraph;
- `thm5_vrspIn_phantom_counterexample`: omitting positive phantom Cartesian in-degree breaks
  Theorem 3 under `vrspIn` (`4 ≤ |V(vrspIn)|` vs `3` vertices);
- `thm5_isolated_edgeless_counterexample`: allowing edgeless bipartite subgraphs with isolated
  vertices breaks Theorem 3 under `vrsp` (`4 ≠ 2` vertices).

Same-row and non-uniform-source counterexamples for Theorem 3 live in `ErrataBipartite.lean`;
counterexamples for Theorems 4–5 and Claim 2 live in `ErrataMatrix.lean`.

## Main declarations

- `errThm1G`, `thm1_vrsp_counterexample`
- `errThm2G`, `thm2_vrsp_counterexample`
- `sec5_req4_disjoint_impossible`, `sec5_req4_counterexample`
- `errInPhantomG`, `errInPhantomMatrix`, `thm5_vrspIn_phantom_counterexample`
- `errEdgelessG`, `errEdgelessMatrix`, `thm5_isolated_edgeless_counterexample`

## Source correspondence

- `threenewgraphdecomposition.tex` (lines 234–242, 280–293,
  1733–1735, 2099–2180).

## Formalization Notes

Corresponding entries are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Helpers

private lemma isAcyclic_of_rank_lt_err {V L : Type*} (G : LabelledDigraph V L)
    (rank : V → ℕ) (h : ∀ u v l, G.Adj u v l → rank u < rank v) : G.IsAcyclic := by
  have hlt : ∀ u v, TransGen G.toDigraph.Adj u v → rank u < rank v := by
    intro u v huv
    induction huv with
    | single h1 => obtain ⟨l, hl⟩ := h1; exact h _ _ l hl
    | tail _ h2 ih => obtain ⟨l, hl⟩ := h2; exact lt_trans ih (h _ _ l hl)
  intro v hv
  exact Nat.lt_irrefl _ (hlt v v hv)

private lemma card_lt_of_ssubset_set {α : Type*} [Finite α] {A B : Set α}
    (hsub : A ⊆ B) {x : α} (hxB : x ∈ B) (hnxA : x ∉ A) :
    Nat.card A < Nat.card B := by
  have : Finite A := Subtype.finite
  have : Finite B := Subtype.finite
  rw [Nat.card_coe_set_eq A, Nat.card_coe_set_eq B]
  exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnxA (h ▸ hxB)⟩)
    (Set.toFinite B)

end Helpers

section CutErrata

/-- A 3-vertex acyclic connected graph (`0 →₀ 2`, `0 →₁ 1`) with cut `X = {0, 1}`, `Y = {2}`
where `1` is a sink inside `X`. -/
@[expose] def errThm1G : LabelledDigraph (Fin 3) (Fin 2) where
  Adj u v l := (u = 0 ∧ v = 2 ∧ l = 0) ∨ (u = 0 ∧ v = 1 ∧ l = 1)

/-- Under `vrspIn`, `errThm1G ≅ (errThm1G / Y) \boxbackslash_{in} (errThm1G / X)`; under full
`vrsp`, `(keep 1, contracted)` is deleted so `|V(vrsp)| < 3` and no isomorphism exists. -/
theorem thm1_vrsp_counterexample :
    Nonempty (Iso errThm1G (vrspIn (errThm1G.contract {2}) (errThm1G.contract {0, 1}))) ∧
    IsEmpty (Iso errThm1G (vrsp (errThm1G.contract {2}) (errThm1G.contract {0, 1}))) := by
  let X : Set (Fin 3) := {0, 1}
  let Y : Set (Fin 3) := {2}
  have hacyc : errThm1G.IsAcyclic := isAcyclic_of_rank_lt_err errThm1G Fin.val fun u v l h ↦ by
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
  have hYne : Y.Nonempty := ⟨2, rfl⟩
  have hdisj : Disjoint X Y := by
    rw [Set.disjoint_left]; intro x hx hy
    simp only [X, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> cases hy
  have huniv : X ∪ Y = Set.univ := by
    ext x; simp only [X, Y, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    fin_cases x <;> simp
  have hfwd : errThm1G.HasNoBackwardArcs X Y := by
    intro y hy x hx l h
    simp only [X, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hx
    subst hy; rcases h with ⟨h0, -⟩ | ⟨h0, -⟩ <;> cases h0
  have hcomp : IsCompleteBipartiteCut errThm1G X Y := by
    rw [isCompleteBipartiteCut_iff_rect hdisj hfwd]
    intro u₁ u₂ v₁ v₂ l hu₁ hu₂ hv₁ hv₂ h₁ h₂
    simp only [X, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hu₁ hu₂ hv₁ hv₂
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;>
      subst hv₁ hv₂ <;> fin_cases l <;> simp [errThm1G] at h₁ h₂ ⊢
  have hsync : OnlyCutSynchronising errThm1G X Y := by
    refine ⟨fun u hu v hv l huv ⟨a, b, hne, x, y, hx, hy, hxy⟩ ↦ ?_,
      fun u hu v hv l huv _ ↦ ?_⟩
    · simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have hl1 : l = 1 := by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          fin_cases l <;> simp [errThm1G] at huv ⊢
      subst hl1
      rcases hxy with ⟨-, -, h⟩ | ⟨rfl, rfl, _⟩
      · cases h
      · have h0 : contractMap X 0 = .contracted := contractMap_of_mem (Or.inl rfl)
        have h1 : contractMap X 1 = .contracted := contractMap_of_mem (Or.inr rfl)
        simp only [h0, h1] at hx hy
        exact hne (hx.symm.trans hy)
    · simp only [Y, Set.mem_singleton_iff] at hu hv
      subst hu hv; rcases huv with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  have hsrc : errThm1G.sources ⊆ X := fun v hv ↦ by
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (Or.inl ⟨rfl, rfl, rfl⟩) ((errThm1G.mem_sources_iff 2).mp hv 0 0)
  let φin := theorem_1_vrspIn errThm1G hacyc hYne hdisj huniv hcomp hsync hsrc hfwd
  let p0 : ContractVertex Y × ContractVertex X := (.keep ⟨0, by simp [Y]⟩, .contracted)
  let p1 : ContractVertex Y × ContractVertex X := (.keep ⟨1, by simp [Y]⟩, .contracted)
  let p2 : ContractVertex Y × ContractVertex X := (.contracted, .keep ⟨2, by simp [X]⟩)
  have hcY0 : contractMap Y 0 = p0.1 := contractMap_of_notMem (by simp [Y])
  have hcY1 : contractMap Y 1 = p1.1 := contractMap_of_notMem (by simp [Y])
  have hcY2 : contractMap Y 2 = p2.1 := contractMap_of_mem rfl
  have hcX0 : contractMap X 0 = p0.2 := contractMap_of_mem (Or.inl rfl)
  have hcX2 : contractMap X 2 = p2.2 := contractMap_of_notMem (by simp [X])
  have h0Y : (errThm1G.contract Y).Adj p0.1 p2.1 0 :=
    ⟨(fun h ↦ by cases h), 0, 2, hcY0, hcY2, Or.inl ⟨rfl, rfl, rfl⟩⟩
  have h0X : (errThm1G.contract X).Adj p0.2 p2.2 0 :=
    ⟨(fun h ↦ by cases h), 0, 2, hcX0, hcX2, Or.inl ⟨rfl, rfl, rfl⟩⟩
  have h1Y : (errThm1G.contract Y).Adj p0.1 p1.1 1 :=
    ⟨fun h ↦ absurd (congrArg (fun q ↦ match q with | .keep a => a.1 | .contracted => 2) h)
      (by decide), 0, 1, hcY0, hcY1, Or.inr ⟨rfl, rfl, rfl⟩⟩
  have hn1X : 1 ∉ (errThm1G.contract X).labels := by
    rintro ⟨a, b, hne, x, y, hx, hy, hxy⟩
    rcases hxy with ⟨-, -, h⟩ | ⟨rfl, rfl, -⟩
    · cases h
    · have h0 : contractMap X 0 = .contracted := contractMap_of_mem (Or.inl rfl)
      have h1 : contractMap X 1 = .contracted := contractMap_of_mem (Or.inr rfl)
      simp only [h0, h1] at hx hy
      exact hne (hx.symm.trans hy)
  have hp1_in : p1 ∈ vrspInSet (errThm1G.contract Y) (errThm1G.contract X) := by
    let Z : Set (ContractVertex Y × ContractVertex X) := {p0, p1, p2}
    refine subset_vrspInSet (Z := Z) (fun q hq ↦ ⟨hq, fun ⟨r, hr⟩ ↦ ?_⟩) (Or.inr (Or.inl rfl))
    rcases hq with rfl | rfl | rfl
    · exfalso; rw [cartesianProd_hasEdge_iff] at hr
      rcases hr with ⟨⟨l, -, x, y, -, hy, hxy⟩, _⟩ | ⟨_, ⟨l, hne, x, y, hx, hy, hxy⟩⟩
      · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · rw [hcY2] at hy; cases hy
        · rw [hcY1] at hy; cases hy
      · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · rw [hcX2] at hy; cases hy
        · have hx0 : contractMap X 0 = p0.2 := hcX0
          have hy1 : contractMap X 1 = p0.2 := contractMap_of_mem (Or.inr rfl)
          exact hne ((hx.symm.trans hx0).trans (hy1.symm.trans hy))
    · exact ⟨p0, Or.inl rfl, 1, Or.inl ⟨h1Y, hn1X, rfl⟩⟩
    · exact ⟨p0, Or.inl rfl, 0, Or.inr (Or.inr ⟨h0Y, h0X⟩)⟩
  have hp1_not : p1 ∉ vrspSet (errThm1G.contract Y) (errThm1G.contract X) := by
    intro hp
    have hp' := (vrspSet_fixed (errThm1G.contract Y) (errThm1G.contract X)).symm ▸ hp
    have hbox : ∃ q, (cartesianProd (errThm1G.contract Y) (errThm1G.contract X)).HasEdge p1 q :=
      ⟨(p1.1, p2.2), 0, Or.inr ⟨rfl, h0X⟩⟩
    obtain ⟨r, -, l, hl⟩ := hp'.2.2 hbox
    rcases hl with ⟨⟨-, x, y, hx, -, hxy⟩, _⟩ | ⟨_, ⟨hne, x, y, hx, hy, hxy⟩, hlY⟩ |
        ⟨⟨-, x, y, hx, -, hxy⟩, _⟩
    · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rw [hcY0] at hx <;> cases hx
    · rcases hxy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, -⟩
      · exact hlY ⟨p0.1, p2.1, h0Y⟩
      · have hy1 : contractMap X 1 = p1.2 := contractMap_of_mem (Or.inr rfl)
        exact hne ((hx.symm.trans hcX0).trans (hy1.symm.trans hy))
    · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rw [hcY0] at hx <;> cases hx
  refine ⟨⟨φin⟩, ⟨fun φ ↦ ?_⟩⟩
  have hlt := card_lt_of_ssubset_set (vrspSet_subset_vrspInSet _ _) hp1_in hp1_not
  have h1 := Nat.card_congr φin.toEquiv
  have h2 := Nat.card_congr φ.toEquiv
  dsimp only [Y, X] at hlt h1
  omega

/-- A 4-vertex acyclic connected graph (`0 →₁ 1`, `0 →₀ 2`, `2 →₂ 3`) with cuts `X₁ = {0, 1}`,
`Y = {2}`, `X₂ = {3}` where `1` is a sink inside `X₁`. -/
@[expose] def errThm2G : LabelledDigraph (Fin 4) (Fin 3) where
  Adj u v l := (u = 0 ∧ v = 1 ∧ l = 1) ∨ (u = 0 ∧ v = 2 ∧ l = 0) ∨ (u = 2 ∧ v = 3 ∧ l = 2)

private def errThm2F : Fin 4 → Fin 3
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2

private lemma errThm2_overlap_eq {u v : Fin 4}
    (h : OverlapRel [({0, 1} : Set (Fin 4)), {3}] u v) : errThm2F u = errThm2F v := by
  induction h with
  | rel a b hr =>
    obtain ⟨s, hs, ha, hb⟩ := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl
    · rcases ha with rfl; rcases hb with rfl; rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Under `vrspIn`, `errThm2G ≅ (errThm2G / Y) \boxbackslash_{in} (errThm2G / X₁ / X₂)`; under
full `vrsp`, `(keep 1, [0])` is deleted so `|V(vrsp)| < 4` and no isomorphism exists. -/
theorem thm2_vrsp_counterexample :
    Nonempty (Iso errThm2G (vrspIn (errThm2G.contract {2}) (errThm2G.contractSeq [{0, 1}, {3}]))) ∧
    IsEmpty (Iso errThm2G (vrsp (errThm2G.contract {2}) (errThm2G.contractSeq [{0, 1}, {3}]))) := by
  let X₁ : Set (Fin 4) := {0, 1}
  let Y : Set (Fin 4) := {2}
  let X₂ : Set (Fin 4) := {3}
  have hacyc : errThm2G.IsAcyclic := isAcyclic_of_rank_lt_err errThm2G Fin.val fun u v l h ↦ by
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
  have hYne : Y.Nonempty := ⟨2, rfl⟩
  have hX2ne : X₂.Nonempty := ⟨3, rfl⟩
  have h1Y : Disjoint X₁ Y := by
    rw [Set.disjoint_left]; intro x hx hy
    simp only [X₁, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> cases hy
  have hYX2 : Disjoint Y X₂ := by
    rw [Set.disjoint_left]; intro x hx hy
    simp only [Y, X₂, Set.mem_singleton_iff] at hx hy
    subst hx; cases hy
  have h12 : Disjoint X₁ X₂ := by
    rw [Set.disjoint_left]; intro x hx hy
    simp only [X₁, X₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> cases hy
  have huniv : X₁ ∪ Y ∪ X₂ = Set.univ := by
    ext x; simp only [X₁, Y, X₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    fin_cases x <;> simp
  have hfwd1Y : errThm2G.HasNoBackwardArcs X₁ Y := by
    intro y hy x hx l h
    simp only [X₁, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hx
    subst hy; rcases h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h3, -⟩
    · cases h0
    · cases h0
    · rcases hx with rfl | rfl <;> cases h3
  have hfwdYX2 : errThm2G.HasNoBackwardArcs Y X₂ := by
    intro y hy x hx l h
    simp only [Y, X₂, Set.mem_singleton_iff] at hy hx
    subst hy hx; rcases h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h2, -⟩
    · cases h0
    · cases h0
    · cases h2
  have hfwd12 : errThm2G.HasNoBackwardArcs X₁ X₂ := by
    intro y hy x hx l h
    simp only [X₁, X₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hx
    subst hy; rcases h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h2, -⟩
    · cases h0
    · cases h0
    · cases h2
  have hcomp1Y : IsCompleteBipartiteCut errThm2G X₁ Y := by
    rw [isCompleteBipartiteCut_iff_rect h1Y hfwd1Y]
    intro u₁ u₂ v₁ v₂ l hu₁ hu₂ hv₁ hv₂ h₁ h₂
    simp only [X₁, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hu₁ hu₂ hv₁ hv₂
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;>
      subst hv₁ hv₂ <;> fin_cases l <;> simp [errThm2G] at h₁ h₂ ⊢
  have hcompYX2 : IsCompleteBipartiteCut errThm2G Y X₂ := by
    rw [isCompleteBipartiteCut_iff_rect hYX2 hfwdYX2]
    intro u₁ u₂ v₁ v₂ l hu₁ hu₂ hv₁ hv₂ h₁ h₂
    simp only [Y, X₂, Set.mem_singleton_iff] at hu₁ hu₂ hv₁ hv₂
    subst hu₁ hu₂ hv₁ hv₂; exact h₁
  have hdisj_lbl :
      Disjoint (errThm2G.cutLabels X₁ X₂)
        (errThm2G.cutLabels X₁ Y ∪ errThm2G.cutLabels Y X₂) := by
    rw [Set.disjoint_left]
    rintro l ⟨u, v, huv, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ _
    · simp only [X₁, X₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      subst hv; rcases huv with ⟨-, h1, -⟩ | ⟨-, h2, -⟩ | ⟨rfl, -⟩
      · cases h1
      · cases h2
      · cases hu <;> contradiction
    · exact hfwd12 u hu v hv l huv
  have hsync : OnlyThreeCutSynchronising errThm2G X₁ Y X₂ := by
    refine ⟨fun u hu v hv l huv ⟨a, b, hne, x, y, hx, hy, hxy⟩ ↦ ?_,
      fun u hu v hv l huv _ ↦ ?_, fun u hu v hv l huv _ ↦ ?_⟩
    · simp only [X₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have hl1 : l = 1 := by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          fin_cases l <;> simp [errThm2G] at huv ⊢
      subst hl1
      rcases hxy with ⟨rfl, rfl, _⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
      · apply hne; rw [← hx, ← hy]
        exact Quotient.sound (EqvGen.rel 0 1 ⟨X₁, by simp, Or.inl rfl, Or.inr rfl⟩)
      all_goals cases h
    · simp only [X₂, Set.mem_singleton_iff] at hu hv; subst hu hv
      rcases huv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    · simp only [Y, Set.mem_singleton_iff] at hu hv; subst hu hv
      rcases huv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ <;> cases h
  have hsrc : errThm2G.sources ⊆ X₁ := fun v hv ↦ by
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ((errThm2G.mem_sources_iff 2).mp hv 0 0)
    · exact absurd (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) ((errThm2G.mem_sources_iff 3).mp hv 2 2)
  let φin := theorem_2_vrspIn errThm2G hacyc hYne hX2ne h1Y hYX2 h12 huniv
    hcomp1Y hcompYX2 hdisj_lbl hsync hsrc hfwd1Y hfwdYX2 hfwd12
  let q0 := Quotient.mk (overlapSetoid [X₁, X₂]) (0 : Fin 4)
  let q2 := Quotient.mk (overlapSetoid [X₁, X₂]) (2 : Fin 4)
  let q3 := Quotient.mk (overlapSetoid [X₁, X₂]) (3 : Fin 4)
  have hne02 : q0 ≠ q2 := fun h ↦ absurd (errThm2_overlap_eq (Quotient.exact h)) (by decide)
  have hne23 : q2 ≠ q3 := fun h ↦ absurd (errThm2_overlap_eq (Quotient.exact h)) (by decide)
  let p0 : ContractVertex Y × Quotient (overlapSetoid [X₁, X₂]) := (.keep ⟨0, by simp [Y]⟩, q0)
  let p1 : ContractVertex Y × Quotient (overlapSetoid [X₁, X₂]) := (.keep ⟨1, by simp [Y]⟩, q0)
  let p2 : ContractVertex Y × Quotient (overlapSetoid [X₁, X₂]) := (.contracted, q2)
  let p3 : ContractVertex Y × Quotient (overlapSetoid [X₁, X₂]) := (.keep ⟨3, by simp [Y]⟩, q3)
  have hcY0 : contractMap Y 0 = p0.1 := contractMap_of_notMem (by simp [Y])
  have hcY1 : contractMap Y 1 = p1.1 := contractMap_of_notMem (by simp [Y])
  have hcY2 : contractMap Y 2 = p2.1 := contractMap_of_mem rfl
  have hcY3 : contractMap Y 3 = p3.1 := contractMap_of_notMem (by simp [Y])
  have h0Y : (errThm2G.contract Y).Adj p0.1 p2.1 0 :=
    ⟨(fun h ↦ by cases h), 0, 2, hcY0, hcY2, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  have h0S : (errThm2G.contractSeq [X₁, X₂]).Adj p0.2 p2.2 0 :=
    ⟨hne02, 0, 2, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  have h1Y_adj : (errThm2G.contract Y).Adj p0.1 p1.1 1 :=
    ⟨fun h ↦ absurd (congrArg (fun q ↦ match q with | .keep a => a.1 | .contracted => 2) h)
      (by decide), 0, 1, hcY0, hcY1, Or.inl ⟨rfl, rfl, rfl⟩⟩
  have h2Y : (errThm2G.contract Y).Adj p2.1 p3.1 2 :=
    ⟨(fun h ↦ by cases h), 2, 3, hcY2, hcY3, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  have h2S : (errThm2G.contractSeq [X₁, X₂]).Adj p2.2 p3.2 2 :=
    ⟨hne23, 2, 3, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  have hn1S : 1 ∉ (errThm2G.contractSeq [X₁, X₂]).labels := by
    rintro ⟨a, b, hne, x, y, hx, hy, hxy⟩
    rcases hxy with ⟨rfl, rfl, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · apply hne; rw [← hx, ← hy]
      exact Quotient.sound (EqvGen.rel 0 1 ⟨X₁, by simp, Or.inl rfl, Or.inr rfl⟩)
    all_goals cases h
  have hp1_in : p1 ∈ vrspInSet (errThm2G.contract Y) (errThm2G.contractSeq [X₁, X₂]) := by
    let Z : Set (ContractVertex Y × Quotient (overlapSetoid [X₁, X₂])) := {p0, p1, p2, p3}
    refine subset_vrspInSet (Z := Z) (fun q hq ↦ ⟨hq, fun ⟨r, hr⟩ ↦ ?_⟩) (Or.inr (Or.inl rfl))
    rcases hq with rfl | rfl | rfl | rfl
    · exfalso; rw [cartesianProd_hasEdge_iff] at hr
      rcases hr with ⟨⟨l, -, x, y, -, hy, hxy⟩, _⟩ | ⟨_, ⟨l, hne, x, y, hx, hy, hxy⟩⟩
      · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · rw [hcY1] at hy; cases hy
        · rw [hcY2] at hy; cases hy
        · rw [hcY3] at hy; cases hy
      · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · apply hne; rw [← hx, ← hy]
          exact Quotient.sound (EqvGen.rel 0 1 ⟨X₁, by simp, Or.inl rfl, Or.inr rfl⟩)
        · exact absurd (errThm2_overlap_eq (Quotient.exact hy)) (by decide)
        · exact absurd (errThm2_overlap_eq (Quotient.exact hy)) (by decide)
    · exact ⟨p0, Or.inl rfl, 1, Or.inl ⟨h1Y_adj, hn1S, rfl⟩⟩
    · exact ⟨p0, Or.inl rfl, 0, Or.inr (Or.inr ⟨h0Y, h0S⟩)⟩
    · exact ⟨p2, Or.inr (Or.inr (Or.inl rfl)), 2, Or.inr (Or.inr ⟨h2Y, h2S⟩)⟩
  have hp1_not : p1 ∉ vrspSet (errThm2G.contract Y) (errThm2G.contractSeq [X₁, X₂]) := by
    intro hp
    have hp' := (vrspSet_fixed (errThm2G.contract Y) (errThm2G.contractSeq [X₁, X₂])).symm ▸ hp
    have hbox : ∃ q, (cartesianProd (errThm2G.contract Y)
        (errThm2G.contractSeq [X₁, X₂])).HasEdge p1 q := ⟨(p1.1, q2), 0, Or.inr ⟨rfl, h0S⟩⟩
    obtain ⟨r, -, l, hl⟩ := hp'.2.2 hbox
    rcases hl with ⟨⟨-, x, y, hx, -, hxy⟩, _⟩ | ⟨_, ⟨hne, x, y, hx, hy, hxy⟩, hlY⟩ |
        ⟨⟨-, x, y, hx, -, hxy⟩, _⟩
    · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · rw [hcY0] at hx; cases hx
      · rw [hcY0] at hx; cases hx
      · rw [hcY2] at hx; cases hx
    · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, -⟩
      · apply hne; rw [← hx, ← hy]
        exact Quotient.sound (EqvGen.rel 0 1 ⟨X₁, by simp, Or.inl rfl, Or.inr rfl⟩)
      · exact hlY ⟨p0.1, p2.1, h0Y⟩
      · exact absurd (errThm2_overlap_eq (Quotient.exact hx)) (by decide)
    · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · rw [hcY0] at hx; cases hx
      · rw [hcY0] at hx; cases hx
      · rw [hcY2] at hx; cases hx
  refine ⟨⟨φin⟩, ⟨fun φ ↦ ?_⟩⟩
  have hlt := card_lt_of_ssubset_set (vrspSet_subset_vrspInSet _ _) hp1_in hp1_not
  have h1 := Nat.card_congr φin.toEquiv
  have h2 := Nat.card_congr φ.toEquiv
  dsimp only [Y, X₁, X₂] at hlt h1
  omega

end CutErrata

section SliceAndPhantomErrata

/-- No two disjoint vertex subsets `R₁, R₂` can contain slices `s₁ ⊆ R₁` and `s₂ ⊆ R₂` with
`(s₁ ∩ s₂).Nonempty`. -/
lemma sec5_req4_disjoint_impossible {V : Type*} (slices : List (Set V)) {R₁ R₂ : Set V}
    (hdisj : Disjoint R₁ R₂) :
    ¬ ∃ s₁ ∈ slices, ∃ s₂ ∈ slices, s₁ ⊆ R₁ ∧ s₂ ⊆ R₂ ∧ (s₁ ∩ s₂).Nonempty := by
  rintro ⟨s₁, _, s₂, _, h1, h2, v, hv1, hv2⟩
  exact hdisj.le_bot ⟨h1 hv1, h2 hv2⟩

/-- On a 2-vertex fiber `Fin 2` with single slice `[Set.univ]`, `SliceFiberConnected` holds while
the literal vertex-division condition fails for `{0} ∪ {1}`. -/
lemma sec5_req4_counterexample :
    SliceFiberConnected ([Set.univ] : List (Set (Fin 2))) (fun _ ↦ ()) () ∧
    ¬ ∃ s₁ ∈ ([Set.univ] : List (Set (Fin 2))), ∃ s₂ ∈ ([Set.univ] : List (Set (Fin 2))),
      s₁ ⊆ {0} ∧ s₂ ⊆ {1} ∧ (s₁ ∩ s₂).Nonempty := by
  refine ⟨fun A₁ A₂ hsplit h1 h2 ↦ ?_, sec5_req4_disjoint_impossible _ (by simp)⟩
  obtain ⟨s₁, hs₁, -, ha₁⟩ := h1
  obtain ⟨s₂, hs₂, -, ha₂⟩ := h2
  rw [List.mem_singleton] at hs₁ hs₂
  subst hs₁ hs₂
  exact ⟨Set.univ, by simp, Set.univ, by simp, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ha₁, ha₂,
    0, Set.mem_univ _, Set.mem_univ _⟩

/-- A 3-vertex acyclic connected bipartite matrix graph (`0 →₀ 2`, `1 →₁ 2`) whose `vrspIn`
retains at least 4 vertices (3 real vertices plus phantom `(row 0, col 2)`). -/
@[expose] def errInPhantomG : LabelledDigraph (Fin 3) (Fin 2) where
  Adj u v l := (u = 0 ∧ v = 2 ∧ l = 0) ∨ (u = 1 ∧ v = 2 ∧ l = 1)

private def errInPhCoord : Fin 3 → Fin 3
  | 0 => 0 | 1 => 2 | 2 => 1

private def errInPhParts (s : Fin 2) :
    BipartiteGridSubgraph errInPhantomG errInPhCoord errInPhCoord where
  label := s
  tailSet := match s with | 0 => {0} | 1 => {1}
  headSet := {2}
  tail_isGrid := by
    fin_cases s
    · refine ⟨{0}, {0}, ⟨0, rfl⟩, ⟨0, rfl⟩, fun i hi j hj ↦ ?_, ?_⟩
      · cases hi; cases hj; exact ⟨0, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [errInPhCoord]
    · refine ⟨{2}, {2}, ⟨2, rfl⟩, ⟨2, rfl⟩, fun i hi j hj ↦ ?_, ?_⟩
      · cases hi; cases hj; exact ⟨1, rfl, rfl⟩
      · ext v; fin_cases v <;> simp [errInPhCoord]
  head_isGrid := ⟨{1}, {1}, ⟨1, rfl⟩, ⟨1, rfl⟩, fun i hi j hj ↦ by
    cases hi; cases hj; exact ⟨2, rfl, rfl⟩, by
    ext v; fin_cases v <;> simp [errInPhCoord]⟩
  disjoint := by
    rw [Set.disjoint_left]; fin_cases s <;> intro x hx hy <;>
      simp only [Set.mem_singleton_iff] at hx hy <;> subst hx <;> cases hy
  adj_mem u v huv := by
    fin_cases s <;> fin_cases u <;> fin_cases v <;> simp [errInPhantomG] at huv ⊢
  semicomplete := Or.inl fun u hu v hv ↦ by
    fin_cases s <;> simp only [Set.mem_singleton_iff] at hu hv <;> subst hu hv <;>
      simp [errInPhantomG]

private lemma errSlice_const {V K : Type*} (coord : V → K) (ks : List K) :
    ∀ s ∈ ks.map (matrixRow coord), ∃ k : K, ∀ v ∈ s, coord v = k := by
  intro s hs; rw [List.mem_map] at hs; obtain ⟨k, _, rfl⟩ := hs; exact ⟨k, fun _ hv ↦ hv⟩

private lemma errSlice_overlap {V K : Type*} (coord : V → K) (ks : List K)
    (hcov : ∀ v, coord v ∈ ks) {u v : V} (h : coord u = coord v) :
    OverlapRel (ks.map (matrixRow coord)) u v :=
  EqvGen.rel u v ⟨matrixRow coord (coord u), List.mem_map.mpr ⟨coord u, hcov u, rfl⟩, rfl, h.symm⟩

/-- Valid `BipartiteMatrixGraph` on `errInPhantomG` (`hsrc_unif` and `hsnk_unif` both hold). -/
def errInPhantomMatrix :
    BipartiteMatrixGraph (I := Fin 3) (J := Fin 3) (ι := Fin 2) errInPhantomG where
  row := errInPhCoord
  col := errInPhCoord
  coord_inj u v h := by
    have h1 := congrArg Prod.fst h
    fin_cases u <;> fin_cases v <;> simp_all [errInPhCoord]
  parts := errInPhParts
  parts_cover_arcs _ _ l _ := ⟨l, rfl⟩
  no_same_row_col u v l h := by
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
  rowSlices := ([0, 1, 2] : List (Fin 3)).map (matrixRow errInPhCoord)
  colSlices := ([0, 1, 2] : List (Fin 3)).map (matrixCol errInPhCoord)
  rowSlices_const := errSlice_const errInPhCoord [0, 1, 2]
  colSlices_const := errSlice_const errInPhCoord [0, 1, 2]
  rowSlices_overlap _ _ h := errSlice_overlap errInPhCoord [0, 1, 2]
    (fun v ↦ by fin_cases v <;> simp [errInPhCoord]) h
  colSlices_overlap _ _ h := errSlice_overlap errInPhCoord [0, 1, 2]
    (fun v ↦ by fin_cases v <;> simp [errInPhCoord]) h

/-- Without positive phantom Cartesian in-degree, `vrspIn` retains phantom `(row 0, col 2)` along
with all 3 real vertices (`4 ≤ |V(vrspIn)|` vs `3`). -/
theorem thm5_vrspIn_phantom_counterexample :
    errInPhantomG.IsAcyclic ∧
    (∀ v : Fin 3, ¬ (v ∈ errInPhantomG.sources ∧ v ∈ errInPhantomG.sinks)) ∧
    IsEmpty (Iso errInPhantomG (vrspIn (errInPhantomG.contractSeq errInPhantomMatrix.rowSlices)
      (errInPhantomG.contractSeq errInPhantomMatrix.colSlices))) := by
  have hacyc : errInPhantomG.IsAcyclic := isAcyclic_of_rank_lt_err errInPhantomG Fin.val
    fun u v l h ↦ by rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
  have hno_iso : ∀ v : Fin 3, ¬ (v ∈ errInPhantomG.sources ∧ v ∈ errInPhantomG.sinks) := by
    intro v ⟨hs, hsn⟩
    fin_cases v
    · exact (errInPhantomG.mem_sinks_iff 0).mp hsn 2 0 (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact (errInPhantomG.mem_sinks_iff 1).mp hsn 2 1 (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact (errInPhantomG.mem_sources_iff 2).mp hs 0 0 (Or.inl ⟨rfl, rfl, rfl⟩)
  let H := coordQuotient errInPhantomG errInPhCoord
  let a0 : Set.range errInPhCoord := ⟨0, 0, rfl⟩
  let a1 : Set.range errInPhCoord := ⟨1, 2, rfl⟩
  let a2 : Set.range errInPhCoord := ⟨2, 1, rfl⟩
  let Z4 : Set (Set.range errInPhCoord × Set.range errInPhCoord) :=
    {(a0, a0), (a2, a2), (a1, a1), (a0, a2)}
  have hZ4_in : Z4 ⊆ vrspInSet H H := by
    refine subset_vrspInSet fun p hp ↦ ⟨hp, fun ⟨r, hr⟩ ↦ ?_⟩
    rcases hp with rfl | rfl | rfl | rfl
    · exfalso; rw [cartesianProd_hasEdge_iff] at hr
      rcases hr with ⟨⟨l, -, x, y, -, hy, hxy⟩, _⟩ | ⟨_, ⟨l, -, x, y, -, hy, hxy⟩⟩ <;>
        · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> cases hy
    · exfalso; rw [cartesianProd_hasEdge_iff] at hr
      rcases hr with ⟨⟨l, -, x, y, -, hy, hxy⟩, _⟩ | ⟨_, ⟨l, -, x, y, -, hy, hxy⟩⟩ <;>
        · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> cases hy
    · refine ⟨(a0, a0), Or.inl rfl, 0, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      all_goals exact ⟨fun h ↦ absurd (congrArg Subtype.val h) (by decide), 0, 2, rfl, rfl,
        Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exfalso; rw [cartesianProd_hasEdge_iff] at hr
      rcases hr with ⟨⟨l, -, x, y, -, hy, hxy⟩, _⟩ | ⟨_, ⟨l, -, x, y, -, hy, hxy⟩⟩ <;>
        · rcases hxy with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> cases hy
  have hrowIso : Iso (errInPhantomG.contractSeq errInPhantomMatrix.rowSlices) H :=
    contractSeqIsoCoordQuotient errInPhantomG _ errInPhCoord
      (overlapRel_iff_coord_eq errInPhCoord errInPhantomMatrix.rowSlices_const
        errInPhantomMatrix.rowSlices_overlap)
  have hcolIso : Iso (errInPhantomG.contractSeq errInPhantomMatrix.colSlices) H :=
    contractSeqIsoCoordQuotient errInPhantomG _ errInPhCoord
      (overlapRel_iff_coord_eq errInPhCoord errInPhantomMatrix.colSlices_const
        errInPhantomMatrix.colSlices_overlap)
  have hcongr := vrspInCongr hrowIso hcolIso
  refine ⟨hacyc, hno_iso, ⟨fun φ ↦ ?_⟩⟩
  have heq := Nat.card_congr (φ.trans hcongr).toEquiv
  have hle : 4 ≤ Nat.card (vrspInSet H H) := by
    have : Finite (Set.range errInPhCoord × Set.range errInPhCoord) := inferInstance
    rw [Nat.card_coe_set_eq]
    have hc4 : Z4.ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [a0, a1, a2, Subtype.ext_iff, Prod.ext_iff]),
        Set.ncard_insert_of_notMem (by simp [a0, a1, a2, Subtype.ext_iff, Prod.ext_iff]),
        Set.ncard_pair (by simp [a0, a1, a2, Subtype.ext_iff, Prod.ext_iff])]
    exact hc4 ▸ Set.ncard_le_ncard hZ4_in (Set.toFinite _)
  rw [Nat.card_fin] at heq
  omega

/-- A 2-vertex edgeless bipartite matrix graph (`Fin 2` with empty arc relation) whose `vrsp`
retains all 4 pairs `(i, j) ∈ Fin 2 × Fin 2`. -/
@[expose] def errEdgelessG : LabelledDigraph (Fin 2) Unit where
  Adj _ _ _ := False

private def errEdgelessParts (_ : Unit) :
    BipartiteGridSubgraph errEdgelessG id id where
  label := ()
  tailSet := {0}
  headSet := {1}
  tail_isGrid := ⟨{0}, {0}, ⟨0, rfl⟩, ⟨0, rfl⟩,
    fun _ hi _ hj ↦ ⟨0, by cases hi; rfl, by cases hj; rfl⟩, by ext v; fin_cases v <;> simp⟩
  head_isGrid := ⟨{1}, {1}, ⟨1, rfl⟩, ⟨1, rfl⟩,
    fun _ hi _ hj ↦ ⟨1, by cases hi; rfl, by cases hj; rfl⟩, by ext v; fin_cases v <;> simp⟩
  disjoint := by simp
  adj_mem _ _ h := False.elim h
  semicomplete := Or.inr fun _ _ _ _ h ↦ False.elim h

/-- Valid `BipartiteMatrixGraph` on the 2-vertex edgeless graph `errEdgelessG`. -/
def errEdgelessMatrix :
    BipartiteMatrixGraph (I := Fin 2) (J := Fin 2) (ι := Unit) errEdgelessG where
  row := id
  col := id
  coord_inj _ _ h := congrArg Prod.fst h
  parts := errEdgelessParts
  parts_cover_arcs _ _ _ h := False.elim h
  no_same_row_col _ _ _ h := False.elim h
  rowSlices := ([0, 1] : List (Fin 2)).map (matrixRow id)
  colSlices := ([0, 1] : List (Fin 2)).map (matrixCol id)
  rowSlices_const := errSlice_const id [0, 1]
  colSlices_const := errSlice_const id [0, 1]
  rowSlices_overlap _ _ h := errSlice_overlap id [0, 1] (fun v ↦ by fin_cases v <;> simp) h
  colSlices_overlap _ _ h := errSlice_overlap id [0, 1] (fun v ↦ by fin_cases v <;> simp) h

/-- Allowing edgeless bipartite subgraphs with isolated vertices breaks Theorem 3 under `vrsp`
(`4 ≠ 2` vertices). -/
theorem thm5_isolated_edgeless_counterexample :
    errEdgelessG.IsAcyclic ∧
    IsEmpty (Iso errEdgelessG (vrsp (errEdgelessG.contractSeq errEdgelessMatrix.rowSlices)
      (errEdgelessG.contractSeq errEdgelessMatrix.colSlices))) := by
  have hacyc : errEdgelessG.IsAcyclic := isAcyclic_of_rank_lt_err errEdgelessG Fin.val
    fun _ _ _ h ↦ False.elim h
  let H := coordQuotient errEdgelessG id
  have hdisj : Disjoint H.labels H.labels := by
    rw [Set.disjoint_left]; rintro l ⟨_, _, _, _, _, _, _, h⟩; exact False.elim h
  have huniv : vrspSet H H = Set.univ := vrspSet_eq_univ_of_disjoint hdisj
  have hrowIso : Iso (errEdgelessG.contractSeq errEdgelessMatrix.rowSlices) H :=
    contractSeqIsoCoordQuotient errEdgelessG _ id
      (overlapRel_iff_coord_eq id errEdgelessMatrix.rowSlices_const
        errEdgelessMatrix.rowSlices_overlap)
  have hcolIso : Iso (errEdgelessG.contractSeq errEdgelessMatrix.colSlices) H :=
    contractSeqIsoCoordQuotient errEdgelessG _ id
      (overlapRel_iff_coord_eq id errEdgelessMatrix.colSlices_const
        errEdgelessMatrix.colSlices_overlap)
  have hcongr := vrspCongr hrowIso hcolIso
  refine ⟨hacyc, ⟨fun φ ↦ ?_⟩⟩
  have heq := Nat.card_congr (φ.trans hcongr).toEquiv
  have eR : Set.range (id : Fin 2 → Fin 2) ≃ Fin 2 :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, x, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have eU : (Set.univ : Set (Set.range (id : Fin 2 → Fin 2) × Set.range (id : Fin 2 → Fin 2))) ≃
      Fin 2 × Fin 2 :=
    (Equiv.Set.univ _).trans (Equiv.prodCongr eR eR)
  have hcard : Nat.card (vrspSet H H) = 4 := by
    rw [huniv, Nat.card_congr eU, Nat.card_prod, Nat.card_fin]
  rw [Nat.card_fin] at heq
  omega

end SliceAndPhantomErrata

end Papers.arxiv_2105_10828
