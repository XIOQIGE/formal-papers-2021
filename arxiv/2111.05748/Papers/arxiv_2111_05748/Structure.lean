module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, R. Raveendra Prathap, T.
   Tamizh Chelvam, "Subgroup sum graphs of finite abelian groups", arXiv:2111.05748,
   https://arxiv.org/abs/2111.05748, DOI: https://doi.org/10.1007/s00373-022-02515-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2111_05748.Cosets

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Structural Decomposition of Subgroup Sum Graphs (Theorem 3.2)

This module proves the complete component decomposition of the extended subgroup sum graph
$\Gamma^+_{G,H}$ and the subgroup sum graph $\Gamma_{G,H}$ for any finite abelian group $G$ and
subgroup $H \le G$ with $|H| = k$ and $|G / H| = m$:

* Every coset $q$ with $2q = 0$ in $G / H$ induces a complete graph $K_k$ in $\Gamma^+_{G,H}$,
  isomorphic to `cocktailPartyGraph (k / 2)` in $\Gamma_{G,H}$ when $q$ has Type 2, and isomorphic
  to `(cocktailPartyGraph ((k - s(H)) / 2)).completeJoin ⊤` on `Fin ((k - s(H)) / 2) × Bool ⊕
  Fin (s(H))` in $\Gamma_{G,H}$ when $q$ has Type 3.
* Every unordered pair $\{H + a, H - a\}$ of Type 1 cosets ($2a \notin H$) induces a complete
  bipartite graph $K_{k,k}$ in $\Gamma^+_{G,H}$ and a crown graph `crownGraph k` ($K_{k,k}$ minus a
  perfect matching) in $\Gamma_{G,H}$.
* Globally, $\Gamma^+_{G,H}$ is canonically isomorphic to the disjoint union (`sigmaGraph`) of
  $m_1 / 2$ copies of `completeBipartiteGraph (Fin k) (Fin k)` and $s(G / H)$ copies of
  `(⊤ : SimpleGraph (Fin k))`, and has $(m + s(G / H)) / 2$ connected components.
* Globally, $\Gamma_{G,H}$ is canonically isomorphic to the disjoint union of $m_1 / 2$ copies of
  `crownGraph k`, $m_2$ copies of `cocktailPartyGraph (k / 2)`, and $m_3$ copies of
  `(cocktailPartyGraph ((k - s(H)) / 2)).completeJoin (⊤ : SimpleGraph (Fin (s(H))))`.

All results are proved under standard Lean axioms.

## Main declarations

* Component carriers & canonical graphs: `ExtendedComponentIndex`, `SubgroupComponentIndex`,
  `type3ComponentGraph`, `extendedModelGraph`, `subgroupModelGraph`.
* Local coset/pair induced graph isomorphisms: `extendedType1PairIso`, `extendedTorsionCosetIso`,
  `subgroupType1PairIso`, `subgroupType2CosetIso`, `subgroupType3CosetIso`.
* Global graph isomorphisms (Theorem 3.2): `extendedSubgroupSumGraphIso`,
  `subgroupSumGraphIso`, `extendedSubgroupSumGraphFinIso`, `subgroupSumGraphFinIso`.
* Connected components of $\Gamma^+_{G,H}$: `natCard_connectedComponent_extendedSubgroupSumGraph`.

## Source correspondence

`main.tex` (`arXiv:2111.05748`), Section 3:
* Theorem 3.2: `extendedSubgroupSumGraphIso`,
  `natCard_connectedComponent_extendedSubgroupSumGraph`, `subgroupSumGraphIso`,
  `subgroupSumGraph_eq_deleteEdges`.
* Coset component structure (pp. 3–4, lines 109–125): `subgroupType1PairIso`,
  `subgroupType2CosetIso`, `subgroupType3CosetIso`, `extendedSubgroupSumGraphFinIso`,
  `subgroupSumGraphFinIso`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2111_05748

open SimpleGraph

/-! ### 1. Canonical model graphs for Type 3 cosets and global disjoint unions -/

section ModelGraphs

/-- The canonical graph on a Type 3 coset of a subgroup of order $k$ with $2$-torsion count $s$:
`K_k` minus a matching of size `(k - s) / 2`, realized as the complete join of
`cocktailPartyGraph ((k - s) / 2)` and `(⊤ : SimpleGraph (Fin s))`. -/
def type3ComponentGraph (k s : ℕ) :
    SimpleGraph ((Fin ((k - s) / 2) × Bool) ⊕ Fin s) :=
  (cocktailPartyGraph ((k - s) / 2)).completeJoin (⊤ : SimpleGraph (Fin s))

/-- Definitional unfolding of `type3ComponentGraph`. -/
theorem type3ComponentGraph_def (k s : ℕ) :
    type3ComponentGraph k s =
      (cocktailPartyGraph ((k - s) / 2)).completeJoin (⊤ : SimpleGraph (Fin s)) := by rfl

@[simp]
theorem type3ComponentGraph_adj_inl (k s : ℕ) (u v : Fin ((k - s) / 2) × Bool) :
    (type3ComponentGraph k s).Adj (.inl u) (.inl v) ↔ u.1 ≠ v.1 := by
  rw [type3ComponentGraph_def, completeJoin_adj_inl, cocktailPartyGraph_adj]

@[simp]
theorem type3ComponentGraph_adj_inr (k s : ℕ) (u v : Fin s) :
    (type3ComponentGraph k s).Adj (.inr u) (.inr v) ↔ u ≠ v := by
  rw [type3ComponentGraph_def, completeJoin_adj_inr, top_adj]

@[simp]
theorem type3ComponentGraph_adj_inl_inr (k s : ℕ) (u : Fin ((k - s) / 2) × Bool) (v : Fin s) :
    (type3ComponentGraph k s).Adj (.inl u) (.inr v) := by
  rw [type3ComponentGraph_def]
  exact completeJoin_adj_inl_inr _ _ u v

@[simp]
theorem type3ComponentGraph_adj_inr_inl (k s : ℕ) (u : Fin s) (v : Fin ((k - s) / 2) × Bool) :
    (type3ComponentGraph k s).Adj (.inr u) (.inl v) := by
  rw [type3ComponentGraph_def]
  exact completeJoin_adj_inr_inl _ _ u v

/-- Index type for the connected components of `extendedSubgroupSumGraph G H`:
Type 1 coset pairs (`inl`) and $2$-torsion cosets in $G / H$ (`inr`). -/
abbrev ExtendedComponentIndex {G : Type*} [AddCommGroup G] (H : AddSubgroup G) : Type _ :=
  Type1CosetPair H ⊕ twoTorsionSubgroup (G ⧸ H)

/-- Vertex fiber over `ExtendedComponentIndex H` with subgroup order `k = |H|`. -/
abbrev ExtendedComponentFiber {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    ExtendedComponentIndex H → Type
  | .inl _ => Fin (Nat.card H) ⊕ Fin (Nat.card H)
  | .inr _ => Fin (Nat.card H)

/-- Component graph over `ExtendedComponentIndex H`: `K_{k,k}` on Type 1 pairs and `K_k` on
$2$-torsion cosets in $G / H$. -/
def extendedComponentFamily {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    (c : ExtendedComponentIndex H) → SimpleGraph (ExtendedComponentFiber H c)
  | .inl _ => completeBipartiteGraph (Fin (Nat.card H)) (Fin (Nat.card H))
  | .inr _ => ⊤

/-- The canonical disjoint-union model graph for `extendedSubgroupSumGraph G H`. -/
def extendedModelGraph (G : Type*) [AddCommGroup G] (H : AddSubgroup G) :
    SimpleGraph (Σ c : ExtendedComponentIndex H, ExtendedComponentFiber H c) :=
  sigmaGraph (extendedComponentFamily H)

/-- Definitional unfolding of `extendedModelGraph`. -/
theorem extendedModelGraph_def (G : Type*) [AddCommGroup G] (H : AddSubgroup G) :
    extendedModelGraph G H = sigmaGraph (extendedComponentFamily H) := by rfl

/-- Index type for the coset-block decomposition of `subgroupSumGraph G H`:
Type 1 coset pairs, Type 2 cosets, and Type 3 cosets. -/
abbrev SubgroupComponentIndex {G : Type*} [AddCommGroup G] (H : AddSubgroup G) : Type _ :=
  (Type1CosetPair H ⊕ {q : G ⧸ H // IsType2Coset H q}) ⊕ {q : G ⧸ H // IsType3Coset H q}

/-- Vertex fiber over `SubgroupComponentIndex H`. -/
abbrev SubgroupComponentFiber {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    SubgroupComponentIndex H → Type
  | .inl (.inl _) => Fin 2 × Fin (Nat.card H)
  | .inl (.inr _) => Fin (Nat.card H / 2) × Bool
  | .inr _ => (Fin ((Nat.card H - twoTorsionCard H) / 2) × Bool) ⊕ Fin (twoTorsionCard H)

/-- Component graph over `SubgroupComponentIndex H`:
`crownGraph k` on Type 1 coset pairs, `cocktailPartyGraph (k / 2)` on Type 2 cosets, and
`type3ComponentGraph k s(H)` on Type 3 cosets. -/
noncomputable def subgroupComponentFamily {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    (c : SubgroupComponentIndex H) → SimpleGraph (SubgroupComponentFiber H c)
  | .inl (.inl _) => crownGraph (Nat.card H)
  | .inl (.inr _) => cocktailPartyGraph (Nat.card H / 2)
  | .inr _ => type3ComponentGraph (Nat.card H) (twoTorsionCard H)

/-- The canonical disjoint-union model graph for `subgroupSumGraph G H`. -/
noncomputable def subgroupModelGraph (G : Type*) [AddCommGroup G] (H : AddSubgroup G) :
    SimpleGraph (Σ c : SubgroupComponentIndex H, SubgroupComponentFiber H c) :=
  sigmaGraph (subgroupComponentFamily H)

/-- Definitional unfolding of `subgroupModelGraph`. -/
theorem subgroupModelGraph_def (G : Type*) [AddCommGroup G] (H : AddSubgroup G) :
    subgroupModelGraph G H = sigmaGraph (subgroupComponentFamily H) := by rfl

end ModelGraphs

/-! ### 2. Coset-level partitioning of G and local adjacency lemmas -/

section NonFiniteHelpers

variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

private lemma add_mem_iff_mk_eq_neg (x y : G) :
    x + y ∈ H ↔ QuotientAddGroup.mk (s := H) x = -QuotientAddGroup.mk (s := H) y := by
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_add, add_eq_zero_iff_eq_neg]

private lemma induce_adj_iff {V : Type*} (Γ : SimpleGraph V) (S : Set V) (u v : S) :
    (Γ.induce S).Adj u v ↔ Γ.Adj u.1 v.1 := Iff.rfl

private def finTwoProdEquivSum (k : ℕ) : Fin 2 × Fin k ≃ Fin k ⊕ Fin k where
  toFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  invFun
    | .inl i => (0, i)
    | .inr i => (1, i)
  left_inv := by
    rintro ⟨b, i⟩
    fin_cases b <;> rfl
  right_inv := by
    rintro (i | i) <;> rfl

private def extendedBlock : ExtendedComponentIndex H → Set G
  | .inl p => {x : G | (x : G ⧸ H) = type1PairCoset H p ∨ (x : G ⧸ H) = -type1PairCoset H p}
  | .inr q => {x : G | (x : G ⧸ H) = q.1}

private lemma type1Coset_mem_unique_pair {q : G ⧸ H} (hq : IsType1Coset H q) :
    ∃! p : Type1CosetPair H, q = type1PairCoset H p ∨ q = -type1PairCoset H p := by
  obtain ⟨⟨p, b⟩, hpb⟩ := (type1CosetPairBoolEquiv H).surjective ⟨q, hq⟩
  refine ⟨p, ?_, ?_⟩
  · have hval : (type1CosetPairBoolEquiv H (p, b)).1 = q := congr_arg Subtype.val hpb
    cases b
    · exact Or.inl (by simpa using hval.symm)
    · exact Or.inr (by simpa using hval.symm)
  · rintro p' (hp' | hp')
    · have heq : type1CosetPairBoolEquiv H (p', false) = ⟨q, hq⟩ :=
        Subtype.ext (by simpa using hp'.symm)
      have hpair := (type1CosetPairBoolEquiv H).injective (heq.trans hpb.symm)
      exact (Prod.ext_iff.mp hpair).1
    · have heq : type1CosetPairBoolEquiv H (p', true) = ⟨q, hq⟩ :=
        Subtype.ext (by simpa using hp'.symm)
      have hpair := (type1CosetPairBoolEquiv H).injective (heq.trans hpb.symm)
      exact (Prod.ext_iff.mp hpair).1

private lemma extendedBlock_cover (x : G) :
    ∃! c : ExtendedComponentIndex H, x ∈ extendedBlock H c := by
  by_cases h1 : IsType1Coset H (x : G ⧸ H)
  · obtain ⟨p, hp, huniq⟩ := type1Coset_mem_unique_pair H h1
    refine ⟨.inl p, hp, ?_⟩
    rintro (p' | q) hm
    · exact congrArg Sum.inl (huniq p' hm)
    · exfalso
      have hxq : (x : G ⧸ H) = q.1 := hm
      exact (isType1Coset_def H _).mp h1 (hxq ▸ mem_twoTorsionSubgroup_iff.mp q.2)
  · have h2 : (2 : ℤ) • (x : G ⧸ H) = 0 := by
      by_contra hne
      exact h1 ((isType1Coset_def H _).mpr hne)
    refine ⟨.inr ⟨(x : G ⧸ H), mem_twoTorsionSubgroup_iff.mpr h2⟩, rfl, ?_⟩
    rintro (p' | q) hm
    · exfalso
      rcases hm with hp' | hp'
      · exact h1 (hp' ▸ isType1Coset_type1PairCoset H p')
      · exact h1 (hp' ▸ (isType1Coset_neg_iff H).mpr (isType1Coset_type1PairCoset H p'))
    · exact congrArg Sum.inr (Subtype.ext hm.symm)

private lemma extendedBlock_neg_closed (c : ExtendedComponentIndex H) {x : G}
    (hx : x ∈ extendedBlock H c) {y : G} (hxy : (y : G ⧸ H) = -(x : G ⧸ H)) :
    y ∈ extendedBlock H c := by
  rcases c with p | q
  · rcases hx with hp | hp
    · exact Or.inr (by rw [hxy, hp])
    · exact Or.inl (by rw [hxy, hp, neg_neg])
  · have hq0 : -q.1 = q.1 :=
      neg_eq_iff_add_eq_zero.mpr (by simpa [two_zsmul] using mem_twoTorsionSubgroup_iff.mp q.2)
    change (y : G ⧸ H) = q.1
    have hx' : (x : G ⧸ H) = q.1 := hx
    rw [hxy, hx', hq0]

private lemma extendedBlock_no_cross ⦃c₁ c₂ : ExtendedComponentIndex H⦄ ⦃x y : G⦄
    (hne : c₁ ≠ c₂) (hx : x ∈ extendedBlock H c₁) (hy : y ∈ extendedBlock H c₂) :
    ¬ (extendedSubgroupSumGraph G H).Adj x y := by
  rw [extendedSubgroupSumGraph_adj]
  rintro ⟨_, hsum⟩
  have hmk : (y : G ⧸ H) = -(x : G ⧸ H) := (add_mem_iff_mk_eq_neg H y x).mp (add_comm x y ▸ hsum)
  have hy1 : y ∈ extendedBlock H c₁ := extendedBlock_neg_closed H c₁ hx hmk
  exact hne ((extendedBlock_cover H y).unique hy1 hy)

private def subgroupBlock : SubgroupComponentIndex H → Set G
  | .inl (.inl p) =>
      {x : G | (x : G ⧸ H) = type1PairCoset H p ∨ (x : G ⧸ H) = -type1PairCoset H p}
  | .inl (.inr q) => {x : G | (x : G ⧸ H) = q.1}
  | .inr q => {x : G | (x : G ⧸ H) = q.1}

private lemma subgroupBlock_cover (x : G) :
    ∃! c : SubgroupComponentIndex H, x ∈ subgroupBlock H c := by
  rcases isType1_or_isType2_or_isType3 H (x : G ⧸ H) with h1 | h2 | h3
  · obtain ⟨p, hp, huniq⟩ := type1Coset_mem_unique_pair H h1
    refine ⟨.inl (.inl p), hp, ?_⟩
    rintro ((p' | q2) | q3) hm
    · exact congrArg (Sum.inl ∘ Sum.inl) (huniq p' hm)
    · exfalso
      have hxq : (x : G ⧸ H) = q2.1 := hm
      exact (isType1Coset_def H _).mp h1 (hxq ▸ ((isType2Coset_def H q2.1).mp q2.2).1)
    · exfalso
      have hxq : (x : G ⧸ H) = q3.1 := hm
      exact (isType1Coset_def H _).mp h1 (hxq ▸ ((isType3Coset_def H q3.1).mp q3.2).1)
  · refine ⟨.inl (.inr ⟨(x : G ⧸ H), h2⟩), rfl, ?_⟩
    rintro ((p' | q2) | q3) hm
    · exfalso
      have hn1 : ¬ IsType1Coset H (x : G ⧸ H) :=
        fun hc ↦ (isType1Coset_def H _).mp hc ((isType2Coset_def H _).mp h2).1
      rcases hm with hp' | hp'
      · exact hn1 (hp' ▸ isType1Coset_type1PairCoset H p')
      · exact hn1 (hp' ▸ (isType1Coset_neg_iff H).mpr (isType1Coset_type1PairCoset H p'))
    · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext hm.symm)
    · exfalso
      have hxq : (x : G ⧸ H) = q3.1 := hm
      exact ((isType2Coset_def H _).mp h2).2 (hxq ▸ (isType3Coset_iff H).mp q3.2)
  · refine ⟨.inr ⟨(x : G ⧸ H), h3⟩, rfl, ?_⟩
    rintro ((p' | q2) | q3) hm
    · exfalso
      have hn1 : ¬ IsType1Coset H (x : G ⧸ H) :=
        fun hc ↦ (isType1Coset_def H _).mp hc ((isType3Coset_def H _).mp h3).1
      rcases hm with hp' | hp'
      · exact hn1 (hp' ▸ isType1Coset_type1PairCoset H p')
      · exact hn1 (hp' ▸ (isType1Coset_neg_iff H).mpr (isType1Coset_type1PairCoset H p'))
    · exfalso
      have hxq : (x : G ⧸ H) = q2.1 := hm
      exact ((isType2Coset_def H _).mp q2.2).2 (hxq ▸ (isType3Coset_iff H).mp h3)
    · exact congrArg Sum.inr (Subtype.ext hm.symm)

private lemma subgroupBlock_neg_closed (c : SubgroupComponentIndex H) {x : G}
    (hx : x ∈ subgroupBlock H c) {y : G} (hxy : (y : G ⧸ H) = -(x : G ⧸ H)) :
    y ∈ subgroupBlock H c := by
  rcases c with (p | q2) | q3
  · rcases hx with hp | hp
    · exact Or.inr (by rw [hxy, hp])
    · exact Or.inl (by rw [hxy, hp, neg_neg])
  · have hq0 : -q2.1 = q2.1 :=
      neg_eq_iff_add_eq_zero.mpr (by simpa [two_zsmul] using ((isType2Coset_def H q2.1).mp q2.2).1)
    have hx' : (x : G ⧸ H) = q2.1 := hx
    change (y : G ⧸ H) = q2.1
    rw [hxy, hx', hq0]
  · have hq0 : -q3.1 = q3.1 :=
      neg_eq_iff_add_eq_zero.mpr (by simpa [two_zsmul] using ((isType3Coset_def H q3.1).mp q3.2).1)
    have hx' : (x : G ⧸ H) = q3.1 := hx
    change (y : G ⧸ H) = q3.1
    rw [hxy, hx', hq0]

private lemma subgroupBlock_no_cross ⦃c₁ c₂ : SubgroupComponentIndex H⦄ ⦃x y : G⦄
    (hne : c₁ ≠ c₂) (hx : x ∈ subgroupBlock H c₁) (hy : y ∈ subgroupBlock H c₂) :
    ¬ (subgroupSumGraph G H).Adj x y := by
  rw [subgroupSumGraph_adj]
  rintro ⟨_, hsum, _⟩
  have hmk : (y : G ⧸ H) = -(x : G ⧸ H) := (add_mem_iff_mk_eq_neg H y x).mp (add_comm x y ▸ hsum)
  have hy1 : y ∈ subgroupBlock H c₁ := subgroupBlock_neg_closed H c₁ hx hmk
  exact hne ((subgroupBlock_cover H y).unique hy1 hy)

end NonFiniteHelpers

section DecompositionProof

variable {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G)

private noncomputable def subgroupFinEquiv : Fin (Nat.card H) ≃ H :=
  (Finite.equivFin H).symm

/-- Bijection from `Fin (Nat.card H) ⊕ Fin (Nat.card H)` to the union of cosets
`type1PairCoset H p` and `-type1PairCoset H p`, pairing `inl i` with `a + h_i` and `inr i` with
`-(a + h_i)` so that matched indices sum to `0`. -/
private noncomputable def type1PairSumVertexEquiv (p : Type1CosetPair H) :
    Fin (Nat.card H) ⊕ Fin (Nat.card H) ≃
      ({x : G | (x : G ⧸ H) = type1PairCoset H p ∨ (x : G ⧸ H) = -type1PairCoset H p} : Set G) := by
  let a := type1PairRep H p
  let eH := subgroupFinEquiv H
  have ha : QuotientAddGroup.mk (s := H) a = type1PairCoset H p := coe_type1PairRep H p
  have hneq : -type1PairCoset H p ≠ type1PairCoset H p := neg_type1PairCoset_ne H p
  refine Equiv.ofBijective
    (fun
      | .inl i => ⟨a + (eH i).1, Or.inl (by
          rw [QuotientAddGroup.mk_add, ha,
            (QuotientAddGroup.eq_zero_iff (eH i).1).mpr (eH i).2, add_zero])⟩
      | .inr i => ⟨-(a + (eH i).1), Or.inr (by
          rw [QuotientAddGroup.mk_neg, QuotientAddGroup.mk_add, ha,
            (QuotientAddGroup.eq_zero_iff (eH i).1).mpr (eH i).2, add_zero])⟩)
    ⟨?_, ?_⟩
  · rintro (i | i) (j | j) h
    · have hv : a + (eH i).1 = a + (eH j).1 := congr_arg Subtype.val h
      have hij : eH i = eH j := Subtype.ext (add_left_cancel hv)
      exact congrArg Sum.inl (eH.injective hij)
    · have hv : a + (eH i).1 = -(a + (eH j).1) := congr_arg Subtype.val h
      have hq : QuotientAddGroup.mk (s := H) (a + (eH i).1) =
          QuotientAddGroup.mk (s := H) (-(a + (eH j).1)) :=
        congrArg (QuotientAddGroup.mk (s := H)) hv
      rw [QuotientAddGroup.mk_add, ha, (QuotientAddGroup.eq_zero_iff _).mpr (eH i).2, add_zero,
        QuotientAddGroup.mk_neg, QuotientAddGroup.mk_add, ha,
        (QuotientAddGroup.eq_zero_iff _).mpr (eH j).2, add_zero] at hq
      exact absurd hq.symm hneq
    · have hv : -(a + (eH i).1) = a + (eH j).1 := congr_arg Subtype.val h
      have hq : QuotientAddGroup.mk (s := H) (-(a + (eH i).1)) =
          QuotientAddGroup.mk (s := H) (a + (eH j).1) :=
        congrArg (QuotientAddGroup.mk (s := H)) hv
      rw [QuotientAddGroup.mk_neg, QuotientAddGroup.mk_add, ha,
        (QuotientAddGroup.eq_zero_iff _).mpr (eH i).2, add_zero,
        QuotientAddGroup.mk_add, ha, (QuotientAddGroup.eq_zero_iff _).mpr (eH j).2,
        add_zero] at hq
      exact absurd hq hneq
    · have hv : -(a + (eH i).1) = -(a + (eH j).1) := congr_arg Subtype.val h
      have hij : eH i = eH j := Subtype.ext (add_left_cancel (neg_injective hv))
      exact congrArg Sum.inr (eH.injective hij)
  · rintro ⟨x, hx | hx⟩
    · have hmem : x - a ∈ H := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hx, ha, sub_self]
      let i := eH.symm ⟨x - a, hmem⟩
      refine ⟨.inl i, Subtype.ext ?_⟩
      have hi : (eH i).1 = x - a := congr_arg Subtype.val (eH.apply_symm_apply ⟨x - a, hmem⟩)
      dsimp
      rw [hi, add_sub_cancel]
    · have hmem : -x - a ∈ H := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_neg,
          hx, neg_neg, ha, sub_self]
      let i := eH.symm ⟨-x - a, hmem⟩
      refine ⟨.inr i, Subtype.ext ?_⟩
      have hi : (eH i).1 = -x - a := congr_arg Subtype.val (eH.apply_symm_apply ⟨-x - a, hmem⟩)
      dsimp
      rw [hi, add_sub_cancel, neg_neg]

private lemma type1PairSumVertexEquiv_inl_mk (p : Type1CosetPair H) (i : Fin (Nat.card H)) :
    QuotientAddGroup.mk (s := H) (type1PairSumVertexEquiv H p (.inl i)).1 = type1PairCoset H p := by
  let eH := subgroupFinEquiv H
  change QuotientAddGroup.mk (s := H) (type1PairRep H p + (eH i).1) = type1PairCoset H p
  rw [QuotientAddGroup.mk_add, coe_type1PairRep,
    (QuotientAddGroup.eq_zero_iff _).mpr (eH i).2, add_zero]

private lemma type1PairSumVertexEquiv_inr_mk (p : Type1CosetPair H) (i : Fin (Nat.card H)) :
    QuotientAddGroup.mk (s := H) (type1PairSumVertexEquiv H p (.inr i)).1 =
      -type1PairCoset H p := by
  let eH := subgroupFinEquiv H
  change QuotientAddGroup.mk (s := H) (-(type1PairRep H p + (eH i).1)) = -type1PairCoset H p
  rw [QuotientAddGroup.mk_neg, QuotientAddGroup.mk_add, coe_type1PairRep,
    (QuotientAddGroup.eq_zero_iff _).mpr (eH i).2, add_zero]

private lemma type1PairSumVertexEquiv_add_eq_zero_iff (p : Type1CosetPair H)
    (i j : Fin (Nat.card H)) :
    (type1PairSumVertexEquiv H p (.inl i)).1 + (type1PairSumVertexEquiv H p (.inr j)).1 = 0 ↔
      i = j := by
  let a := type1PairRep H p
  let eH := subgroupFinEquiv H
  change (a + (eH i).1) + -(a + (eH j).1) = 0 ↔ i = j
  rw [add_neg_eq_zero]
  constructor
  · intro h
    exact eH.injective (Subtype.ext (add_left_cancel h))
  · rintro rfl
    rfl

/-- Local isomorphism on a Type 1 coset pair in `extendedSubgroupSumGraph G H`:
the subgraph induced on `(H + a) ∪ (H - a)` is isomorphic to `K_{k,k}`. -/
noncomputable def extendedType1PairIso (p : Type1CosetPair H) :
    completeBipartiteGraph (Fin (Nat.card H)) (Fin (Nat.card H)) ≃g
      (extendedSubgroupSumGraph G H).induce
        {x : G | (x : G ⧸ H) = type1PairCoset H p ∨ (x : G ⧸ H) = -type1PairCoset H p} where
  toEquiv := type1PairSumVertexEquiv H p
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · rw [induce_adj_iff, extendedSubgroupSumGraph_adj]
      have hb : ¬ (completeBipartiteGraph (Fin (Nat.card H)) (Fin (Nat.card H))).Adj
          (.inl i) (.inl j) := by simp
      simp only [hb, iff_false, not_and]
      intro _ hsum
      have hq := (add_mem_iff_mk_eq_neg H _ _).mp hsum
      rw [type1PairSumVertexEquiv_inl_mk, type1PairSumVertexEquiv_inl_mk] at hq
      exact neg_type1PairCoset_ne H p hq.symm
    · rw [induce_adj_iff, extendedSubgroupSumGraph_adj]
      have hb : (completeBipartiteGraph (Fin (Nat.card H)) (Fin (Nat.card H))).Adj
          (.inl i) (.inr j) := by simp
      simp only [hb, iff_true]
      have hq1 := type1PairSumVertexEquiv_inl_mk H p i
      have hq2 := type1PairSumVertexEquiv_inr_mk H p j
      refine ⟨fun h ↦ ?_, ?_⟩
      · have hmk := congrArg (QuotientAddGroup.mk (s := H)) h
        rw [hq1, hq2] at hmk
        exact neg_type1PairCoset_ne H p hmk.symm
      · rw [add_mem_iff_mk_eq_neg, hq1, hq2, neg_neg]
    · rw [induce_adj_iff, extendedSubgroupSumGraph_adj]
      have hb : (completeBipartiteGraph (Fin (Nat.card H)) (Fin (Nat.card H))).Adj
          (.inr i) (.inl j) := by simp
      simp only [hb, iff_true]
      have hq1 := type1PairSumVertexEquiv_inr_mk H p i
      have hq2 := type1PairSumVertexEquiv_inl_mk H p j
      refine ⟨fun h ↦ ?_, ?_⟩
      · have hmk := congrArg (QuotientAddGroup.mk (s := H)) h
        rw [hq1, hq2] at hmk
        exact neg_type1PairCoset_ne H p hmk
      · rw [add_mem_iff_mk_eq_neg, hq1, hq2]
    · rw [induce_adj_iff, extendedSubgroupSumGraph_adj]
      have hb : ¬ (completeBipartiteGraph (Fin (Nat.card H)) (Fin (Nat.card H))).Adj
          (.inr i) (.inr j) := by simp
      simp only [hb, iff_false, not_and]
      intro _ hsum
      have hq := (add_mem_iff_mk_eq_neg H _ _).mp hsum
      rw [type1PairSumVertexEquiv_inr_mk, type1PairSumVertexEquiv_inr_mk, neg_neg] at hq
      exact neg_type1PairCoset_ne H p hq

/-- Local isomorphism on a Type 1 coset pair in `subgroupSumGraph G H`:
the subgraph induced on `(H + a) ∪ (H - a)` is isomorphic to `crownGraph k` ($K_{k,k}$ minus a
perfect matching). -/
noncomputable def subgroupType1PairIso (p : Type1CosetPair H) :
    crownGraph (Nat.card H) ≃g
      (subgroupSumGraph G H).induce
        {x : G | (x : G ⧸ H) = type1PairCoset H p ∨ (x : G ⧸ H) = -type1PairCoset H p} where
  toEquiv := (finTwoProdEquivSum (Nat.card H)).trans (type1PairSumVertexEquiv H p)
  map_rel_iff' := by
    rintro ⟨b₁, i⟩ ⟨b₂, j⟩
    fin_cases b₁ <;> fin_cases b₂
    · rw [induce_adj_iff, subgroupSumGraph_adj]
      have hc : ¬ (crownGraph (Nat.card H)).Adj (0, i) (0, j) := by simp
      simp only [Fin.zero_eta, hc, iff_false, not_and]
      intro _ hsum _
      have hq := (add_mem_iff_mk_eq_neg H _ _).mp hsum
      change QuotientAddGroup.mk (s := H) (type1PairSumVertexEquiv H p (.inl i)).1 =
        -QuotientAddGroup.mk (s := H) (type1PairSumVertexEquiv H p (.inl j)).1 at hq
      rw [type1PairSumVertexEquiv_inl_mk, type1PairSumVertexEquiv_inl_mk] at hq
      exact neg_type1PairCoset_ne H p hq.symm
    · rw [induce_adj_iff, subgroupSumGraph_adj]
      have hc : (crownGraph (Nat.card H)).Adj (0, i) (1, j) ↔ i ≠ j := by simp
      simp only [Fin.zero_eta, Fin.mk_one, hc]
      change (type1PairSumVertexEquiv H p (.inl i)).1 ≠ (type1PairSumVertexEquiv H p (.inr j)).1 ∧
        (type1PairSumVertexEquiv H p (.inl i)).1 + (type1PairSumVertexEquiv H p (.inr j)).1 ∈ H ∧
        (type1PairSumVertexEquiv H p (.inl i)).1 + (type1PairSumVertexEquiv H p (.inr j)).1 ≠ 0 ↔
        i ≠ j
      have hadj : (extendedSubgroupSumGraph G H).Adj
          (type1PairSumVertexEquiv H p (.inl i)).1
          (type1PairSumVertexEquiv H p (.inr j)).1 :=
        (extendedType1PairIso H p).map_rel_iff'.mpr
          (by simp : (completeBipartiteGraph _ _).Adj (.inl i) (.inr j))
      rw [extendedSubgroupSumGraph_adj] at hadj
      have h0 : (type1PairSumVertexEquiv H p (.inl i)).1 +
          (type1PairSumVertexEquiv H p (.inr j)).1 ≠ 0 ↔ i ≠ j :=
        (type1PairSumVertexEquiv_add_eq_zero_iff H p i j).not
      exact ⟨fun ⟨_, _, hne⟩ ↦ h0.mp hne, fun hij ↦ ⟨hadj.1, hadj.2, h0.mpr hij⟩⟩
    · rw [induce_adj_iff, subgroupSumGraph_adj]
      have hc : (crownGraph (Nat.card H)).Adj (1, i) (0, j) ↔ i ≠ j := by simp
      simp only [Fin.mk_one, Fin.zero_eta, hc]
      change (type1PairSumVertexEquiv H p (.inr i)).1 ≠ (type1PairSumVertexEquiv H p (.inl j)).1 ∧
        (type1PairSumVertexEquiv H p (.inr i)).1 + (type1PairSumVertexEquiv H p (.inl j)).1 ∈ H ∧
        (type1PairSumVertexEquiv H p (.inr i)).1 + (type1PairSumVertexEquiv H p (.inl j)).1 ≠ 0 ↔
        i ≠ j
      have hadj : (extendedSubgroupSumGraph G H).Adj
          (type1PairSumVertexEquiv H p (.inr i)).1
          (type1PairSumVertexEquiv H p (.inl j)).1 :=
        (extendedType1PairIso H p).map_rel_iff'.mpr
          (by simp : (completeBipartiteGraph _ _).Adj (.inr i) (.inl j))
      rw [extendedSubgroupSumGraph_adj] at hadj
      have h0 : (type1PairSumVertexEquiv H p (.inr i)).1 +
          (type1PairSumVertexEquiv H p (.inl j)).1 ≠ 0 ↔ i ≠ j := by
        rw [add_comm, ne_eq, type1PairSumVertexEquiv_add_eq_zero_iff, eq_comm]
      exact ⟨fun ⟨_, _, hne⟩ ↦ h0.mp hne, fun hij ↦ ⟨hadj.1, hadj.2, h0.mpr hij⟩⟩
    · rw [induce_adj_iff, subgroupSumGraph_adj]
      have hc : ¬ (crownGraph (Nat.card H)).Adj (1, i) (1, j) := by simp
      simp only [Fin.mk_one, hc, iff_false, not_and]
      intro _ hsum _
      have hq := (add_mem_iff_mk_eq_neg H _ _).mp hsum
      change QuotientAddGroup.mk (s := H) (type1PairSumVertexEquiv H p (.inr i)).1 =
        -QuotientAddGroup.mk (s := H) (type1PairSumVertexEquiv H p (.inr j)).1 at hq
      rw [type1PairSumVertexEquiv_inr_mk, type1PairSumVertexEquiv_inr_mk, neg_neg] at hq
      exact neg_type1PairCoset_ne H p hq

/-- Local isomorphism on any $2$-torsion coset $q \in S(G / H)$ in `extendedSubgroupSumGraph G H`:
the induced subgraph on $q$ is isomorphic to `(⊤ : SimpleGraph (Fin |H|))`. -/
noncomputable def extendedTorsionCosetIso (q : twoTorsionSubgroup (G ⧸ H)) :
    (⊤ : SimpleGraph (Fin (Nat.card H))) ≃g
      (extendedSubgroupSumGraph G H).induce {x : G | (x : G ⧸ H) = q.1} := by
  let e : Fin (Nat.card H) ≃ {x : G // (x : G ⧸ H) = q.1} :=
    (Finite.equivFinOfCardEq (natCard_coset H q.1)).symm
  have hneg : -q.1 = q.1 := by
    have h2 : (2 : ℤ) • q.1 = 0 := mem_twoTorsionSubgroup_iff.mp q.2
    exact neg_eq_iff_add_eq_zero.mpr (by simpa [two_zsmul] using h2)
  refine
    { toEquiv := e
      map_rel_iff' := fun {i j} ↦ ?_ }
  rw [induce_adj_iff, extendedSubgroupSumGraph_adj, top_adj]
  constructor
  · rintro ⟨hne, _⟩
    exact fun hij ↦ hne (congrArg (fun k ↦ (e k).1) hij)
  · intro hij
    refine ⟨fun hval ↦ hij (e.injective (Subtype.ext hval)), ?_⟩
    rw [add_mem_iff_mk_eq_neg]
    have hi : QuotientAddGroup.mk (s := H) (e i).1 = q.1 := (e i).2
    have hj : QuotientAddGroup.mk (s := H) (e j).1 = q.1 := (e j).2
    rw [hi, hj, hneg]

/-- Local isomorphism on a Type 2 coset in `subgroupSumGraph G H`:
the induced subgraph on $q$ is isomorphic to `cocktailPartyGraph (|H| / 2)`. -/
noncomputable def subgroupType2CosetIso (q : {q : G ⧸ H // IsType2Coset H q}) :
    cocktailPartyGraph (Nat.card H / 2) ≃g
      (subgroupSumGraph G H).induce {x : G | (x : G ⧸ H) = q.1} := by
  let hpair := exists_type2_coset_pair_equiv H q.2
  let e : Fin (Nat.card H / 2) × Bool ≃ {x : G // (x : G ⧸ H) = q.1} := hpair.2.choose
  have he : ∀ i : Fin (Nat.card H / 2), (e (i, true)).1 = -(e (i, false)).1 :=
    hpair.2.choose_spec
  have hneg : -q.1 = q.1 := by
    have h2 := ((isType2Coset_def H q.1).mp q.2).1
    exact neg_eq_iff_add_eq_zero.mpr (by simpa [two_zsmul] using h2)
  refine
    { toEquiv := e
      map_rel_iff' := ?_ }
  rintro ⟨i, b₁⟩ ⟨j, b₂⟩
  rw [induce_adj_iff, subgroupSumGraph_adj, cocktailPartyGraph_adj]
  constructor
  · rintro ⟨hne, _, hsum0⟩ hij
    dsimp at hij
    subst hij
    cases b₁ <;> cases b₂
    · exact hne rfl
    · exact hsum0 (by change (e (i, false)).1 + (e (i, true)).1 = 0; rw [he i, add_neg_cancel])
    · exact hsum0 (by change (e (i, true)).1 + (e (i, false)).1 = 0; rw [he i, neg_add_cancel])
    · exact hne rfl
  · intro hij
    dsimp at hij
    have hne_pair : (i, b₁) ≠ (j, b₂) := fun h ↦ hij (Prod.ext_iff.mp h).1
    have hne : (e (i, b₁)).1 ≠ (e (j, b₂)).1 :=
      fun h ↦ hne_pair (e.injective (Subtype.ext h))
    have hH : (e (i, b₁)).1 + (e (j, b₂)).1 ∈ H := by
      rw [add_mem_iff_mk_eq_neg]
      have hi : QuotientAddGroup.mk (s := H) (e (i, b₁)).1 = q.1 := (e (i, b₁)).2
      have hj : QuotientAddGroup.mk (s := H) (e (j, b₂)).1 = q.1 := (e (j, b₂)).2
      rw [hi, hj, hneg]
    refine ⟨hne, hH, fun h0 ↦ hij ?_⟩
    have heq_neg : (e (j, b₂)).1 = -(e (i, b₁)).1 := eq_neg_of_add_eq_zero_right h0
    have htarget : (e (i, !b₁)).1 = -(e (i, b₁)).1 := by
      cases b₁
      · exact he i
      · simp only [Bool.not_true]
        rw [he i, neg_neg]
    have hpair_eq : (j, b₂) = (i, !b₁) :=
      e.injective (Subtype.ext (heq_neg.trans htarget.symm))
    exact (Prod.ext_iff.mp hpair_eq).1.symm

/-- Local isomorphism on a Type 3 coset in `subgroupSumGraph G H`:
the induced subgraph on $q$ is isomorphic to `type3ComponentGraph |H| s(H)`. -/
noncomputable def subgroupType3CosetIso (q : {q : G ⧸ H // IsType3Coset H q}) :
    type3ComponentGraph (Nat.card H) (twoTorsionCard H) ≃g
      (subgroupSumGraph G H).induce {x : G | (x : G ⧸ H) = q.1} := by
  classical
  let hsplit := exists_type3_coset_split_equiv H q.2
  let e₂ : Fin (twoTorsionCard H) ≃ {x : G // (x : G ⧸ H) = q.1 ∧ (2 : ℤ) • x = 0} :=
    Classical.choice hsplit.2.1
  let e₁ : Fin ((Nat.card H - twoTorsionCard H) / 2) × Bool ≃
      {x : G // (x : G ⧸ H) = q.1 ∧ (2 : ℤ) • x ≠ 0} :=
    hsplit.2.2.choose
  have he₁ : ∀ i, (e₁ (i, true)).1 = -(e₁ (i, false)).1 := hsplit.2.2.choose_spec
  have hneg : -q.1 = q.1 := by
    have h2 := ((isType3Coset_def H q.1).mp q.2).1
    exact neg_eq_iff_add_eq_zero.mpr (by simpa [two_zsmul] using h2)
  let glue : {x : G // (x : G ⧸ H) = q.1 ∧ (2 : ℤ) • x ≠ 0} ⊕
      {x : G // (x : G ⧸ H) = q.1 ∧ (2 : ℤ) • x = 0} ≃ {x : G // (x : G ⧸ H) = q.1} :=
    { toFun := fun
        | .inl x => ⟨x.1, x.2.1⟩
        | .inr x => ⟨x.1, x.2.1⟩
      invFun := fun x ↦
        if h2 : (2 : ℤ) • x.1 = 0 then .inr ⟨x.1, x.2, h2⟩ else .inl ⟨x.1, x.2, h2⟩
      left_inv := by rintro (⟨x, hx, h2⟩ | ⟨x, hx, h2⟩) <;> simp [h2]
      right_inv := fun x ↦ by dsimp; split_ifs <;> rfl }
  let eTotal := (e₁.sumCongr e₂).trans glue
  refine
    { toEquiv := eTotal
      map_rel_iff' := ?_ }
  rintro (⟨i, b₁⟩ | i) (⟨j, b₂⟩ | j)
  · rw [induce_adj_iff, subgroupSumGraph_adj, type3ComponentGraph_adj_inl]
    change (e₁ (i, b₁)).1 ≠ (e₁ (j, b₂)).1 ∧
      (e₁ (i, b₁)).1 + (e₁ (j, b₂)).1 ∈ H ∧
      (e₁ (i, b₁)).1 + (e₁ (j, b₂)).1 ≠ 0 ↔ i ≠ j
    constructor
    · rintro ⟨hne, _, h0⟩ hij
      subst hij
      cases b₁ <;> cases b₂
      · exact hne rfl
      · exact h0 (by rw [he₁ i, add_neg_cancel])
      · exact h0 (by rw [he₁ i, neg_add_cancel])
      · exact hne rfl
    · intro hij
      have hne_p : (i, b₁) ≠ (j, b₂) := fun h ↦ hij (Prod.ext_iff.mp h).1
      refine ⟨fun h ↦ hne_p (e₁.injective (Subtype.ext h)), ?_, fun h0 ↦ hij ?_⟩
      · rw [add_mem_iff_mk_eq_neg]
        have hi : QuotientAddGroup.mk (s := H) (e₁ (i, b₁)).1 = q.1 := (e₁ (i, b₁)).2.1
        have hj : QuotientAddGroup.mk (s := H) (e₁ (j, b₂)).1 = q.1 := (e₁ (j, b₂)).2.1
        rw [hi, hj, hneg]
      · have heq_neg : (e₁ (j, b₂)).1 = -(e₁ (i, b₁)).1 := eq_neg_of_add_eq_zero_right h0
        have htarget : (e₁ (i, !b₁)).1 = -(e₁ (i, b₁)).1 := by
          cases b₁
          · exact he₁ i
          · simp only [Bool.not_true]; rw [he₁ i, neg_neg]
        have hp : (j, b₂) = (i, !b₁) :=
          e₁.injective (Subtype.ext (heq_neg.trans htarget.symm))
        exact (Prod.ext_iff.mp hp).1.symm
  · rw [induce_adj_iff, subgroupSumGraph_adj]
    simp only [type3ComponentGraph_adj_inl_inr, iff_true]
    change (e₁ (i, b₁)).1 ≠ (e₂ j).1 ∧
      (e₁ (i, b₁)).1 + (e₂ j).1 ∈ H ∧
      (e₁ (i, b₁)).1 + (e₂ j).1 ≠ 0
    have hne : (e₁ (i, b₁)).1 ≠ (e₂ j).1 := fun h ↦ (e₁ (i, b₁)).2.2 (h ▸ (e₂ j).2.2)
    refine ⟨hne, ?_, ?_⟩
    · rw [add_mem_iff_mk_eq_neg]
      have hi : QuotientAddGroup.mk (s := H) (e₁ (i, b₁)).1 = q.1 := (e₁ (i, b₁)).2.1
      have hj : QuotientAddGroup.mk (s := H) (e₂ j).1 = q.1 := (e₂ j).2.1
      rw [hi, hj, hneg]
    · intro h0
      have hneg_eq : (e₁ (i, b₁)).1 = -(e₂ j).1 := eq_neg_of_add_eq_zero_left h0
      have h2j : -(e₂ j).1 = (e₂ j).1 :=
        neg_eq_iff_add_eq_zero.mpr (by simpa [two_zsmul] using (e₂ j).2.2)
      exact hne (hneg_eq.trans h2j)
  · rw [induce_adj_iff, subgroupSumGraph_adj]
    simp only [type3ComponentGraph_adj_inr_inl, iff_true]
    change (e₂ i).1 ≠ (e₁ (j, b₂)).1 ∧
      (e₂ i).1 + (e₁ (j, b₂)).1 ∈ H ∧
      (e₂ i).1 + (e₁ (j, b₂)).1 ≠ 0
    have hne : (e₂ i).1 ≠ (e₁ (j, b₂)).1 := fun h ↦ (e₁ (j, b₂)).2.2 (h ▸ (e₂ i).2.2)
    refine ⟨hne, ?_, ?_⟩
    · rw [add_mem_iff_mk_eq_neg]
      have hi : QuotientAddGroup.mk (s := H) (e₂ i).1 = q.1 := (e₂ i).2.1
      have hj : QuotientAddGroup.mk (s := H) (e₁ (j, b₂)).1 = q.1 := (e₁ (j, b₂)).2.1
      rw [hi, hj, hneg]
    · intro h0
      have hneg_eq : (e₁ (j, b₂)).1 = -(e₂ i).1 := eq_neg_of_add_eq_zero_right h0
      have h2i : -(e₂ i).1 = (e₂ i).1 :=
        neg_eq_iff_add_eq_zero.mpr (by simpa [two_zsmul] using (e₂ i).2.2)
      exact hne (hneg_eq.trans h2i).symm
  · rw [induce_adj_iff, subgroupSumGraph_adj, type3ComponentGraph_adj_inr]
    change (e₂ i).1 ≠ (e₂ j).1 ∧
      (e₂ i).1 + (e₂ j).1 ∈ H ∧
      (e₂ i).1 + (e₂ j).1 ≠ 0 ↔ i ≠ j
    constructor
    · rintro ⟨hne, _, _⟩ hij
      exact hne (congrArg (fun k ↦ (e₂ k).1) hij)
    · intro hij
      have hne : (e₂ i).1 ≠ (e₂ j).1 := fun h ↦ hij (e₂.injective (Subtype.ext h))
      refine ⟨hne, ?_, ?_⟩
      · rw [add_mem_iff_mk_eq_neg]
        have hi : QuotientAddGroup.mk (s := H) (e₂ i).1 = q.1 := (e₂ i).2.1
        have hj : QuotientAddGroup.mk (s := H) (e₂ j).1 = q.1 := (e₂ j).2.1
        rw [hi, hj, hneg]
      · intro h0
        have hneg_eq : (e₂ i).1 = -(e₂ j).1 := eq_neg_of_add_eq_zero_left h0
        have h2j : -(e₂ j).1 = (e₂ j).1 :=
          neg_eq_iff_add_eq_zero.mpr (by simpa [two_zsmul] using (e₂ j).2.2)
        exact hne (hneg_eq.trans h2j)

/-! ### 3. Global block-partition helper and Theorem 3.2 isomorphisms -/

private noncomputable def sigmaGraphIsoOfBlockPartition {V ι : Type*} (Γ : SimpleGraph V)
    {W : ι → Type*} (F : ∀ i, SimpleGraph (W i)) (B : ι → Set V)
    (hcover : ∀ x : V, ∃! i : ι, x ∈ B i)
    (hno_cross : ∀ ⦃i j : ι⦄ ⦃x y : V⦄, i ≠ j → x ∈ B i → y ∈ B j → ¬ Γ.Adj x y)
    (iso : ∀ i, F i ≃g Γ.induce (B i)) :
    sigmaGraph F ≃g Γ := by
  let toV : (Σ i, W i) → V := fun ⟨i, w⟩ ↦ (iso i w).1
  have hbij : Function.Bijective toV := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, u⟩ ⟨j, v⟩ h
      dsimp [toV] at h
      have hi : (iso i u).1 ∈ B i := (iso i u).2
      have hj : (iso i u).1 ∈ B j := h ▸ (iso j v).2
      have hij : i = j := (hcover (iso i u).1).unique hi hj
      subst hij
      have huv : u = v := (iso i).injective (Subtype.ext h)
      rw [huv]
    · intro x
      obtain ⟨i, hxi, _⟩ := hcover x
      exact ⟨⟨i, (iso i).symm ⟨x, hxi⟩⟩,
        congr_arg Subtype.val ((iso i).apply_symm_apply ⟨x, hxi⟩)⟩
  refine
    { toEquiv := Equiv.ofBijective toV hbij
      map_rel_iff' := ?_ }
  rintro ⟨i, u⟩ ⟨j, v⟩
  change Γ.Adj (iso i u).1 (iso j v).1 ↔ (sigmaGraph F).Adj ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    rw [sigmaGraph_adj_mk_mk]
    exact (iso i).map_rel_iff'
  · have hns : ¬ (sigmaGraph F).Adj ⟨i, u⟩ ⟨j, v⟩ := sigmaGraph_adj_of_fst_ne F hij
    simp only [hns, iff_false]
    exact hno_cross hij (iso i u).2 (iso j v).2

/-- **Theorem 3.2 (a)** (Global isomorphism):
The extended subgroup sum graph $\Gamma^+_{G,H}$ is isomorphic to `extendedModelGraph G H`, the
disjoint union of $m_1 / 2$ copies of $K_{k,k}$ and $s(G / H)$ copies of $K_k$ ($k = |H|$). -/
noncomputable def extendedSubgroupSumGraphIso :
    extendedModelGraph G H ≃g extendedSubgroupSumGraph G H :=
  sigmaGraphIsoOfBlockPartition (extendedSubgroupSumGraph G H)
    (extendedComponentFamily H) (extendedBlock H) (extendedBlock_cover H)
    (extendedBlock_no_cross H) fun
      | .inl p => extendedType1PairIso H p
      | .inr q => extendedTorsionCosetIso H q

/-- **Theorem 3.2 (b)** (Global isomorphism):
The subgroup sum graph $\Gamma_{G,H}$ is isomorphic to `subgroupModelGraph G H`, the disjoint union
of $m_1 / 2$ copies of `crownGraph |H|`, $m_2$ copies of `cocktailPartyGraph (|H| / 2)`, and $m_3$
copies of `type3ComponentGraph |H| s(H)`. -/
noncomputable def subgroupSumGraphIso :
    subgroupModelGraph G H ≃g subgroupSumGraph G H :=
  sigmaGraphIsoOfBlockPartition (subgroupSumGraph G H)
    (subgroupComponentFamily H) (subgroupBlock H) (subgroupBlock_cover H)
    (subgroupBlock_no_cross H) fun
      | .inl (.inl p) => subgroupType1PairIso H p
      | .inl (.inr q) => subgroupType2CosetIso H q
      | .inr q => subgroupType3CosetIso H q

/-- Explicit numerical `Fin`-indexed global isomorphism for `extendedSubgroupSumGraph G H`, with
`m₁ / 2` copies of `K_{k,k}` and `s(G / H)` copies of `K_k`. -/
noncomputable def extendedSubgroupSumGraphFinIso :
    (sigmaGraph fun _ : Fin (type1CosetCount H / 2) ↦
        completeBipartiteGraph (Fin (Nat.card H)) (Fin (Nat.card H))) ⊕g
      (sigmaGraph fun _ : Fin (twoTorsionCard (G ⧸ H)) ↦
        (⊤ : SimpleGraph (Fin (Nat.card H)))) ≃g
      extendedSubgroupSumGraph G H := by
  let e1 : Fin (type1CosetCount H / 2) ≃ Type1CosetPair H :=
    (Finite.equivFinOfCardEq (natCard_type1CosetPair H)).symm
  let e2 : Fin (twoTorsionCard (G ⧸ H)) ≃ twoTorsionSubgroup (G ⧸ H) :=
    (Finite.equivFinOfCardEq (twoTorsionCard_def (G ⧸ H)).symm).symm
  let iso1 : (sigmaGraph fun _ : Fin (type1CosetCount H / 2) ↦
      completeBipartiteGraph (Fin (Nat.card H)) (Fin (Nat.card H))) ≃g
      sigmaGraph (fun p : Type1CosetPair H ↦ extendedComponentFamily H (.inl p)) :=
    sigmaGraphCongrIso e1 fun _ ↦ Iso.refl
  let iso2 : (sigmaGraph fun _ : Fin (twoTorsionCard (G ⧸ H)) ↦
      (⊤ : SimpleGraph (Fin (Nat.card H)))) ≃g
      sigmaGraph (fun q : twoTorsionSubgroup (G ⧸ H) ↦ extendedComponentFamily H (.inr q)) :=
    sigmaGraphCongrIso e2 fun _ ↦ Iso.refl
  exact (Iso.sumCongr iso1 iso2).trans
    ((sigmaGraphSumIso (extendedComponentFamily H)).symm.trans (extendedSubgroupSumGraphIso H))

/-- Explicit numerical `Fin`-indexed global isomorphism for `subgroupSumGraph G H`, with
`m₁ / 2` copies of `crownGraph k`, `m₂` copies of `cocktailPartyGraph (k / 2)`, and `m₃` copies of
`type3ComponentGraph k s(H)`. -/
noncomputable def subgroupSumGraphFinIso :
    ((sigmaGraph fun _ : Fin (type1CosetCount H / 2) ↦ crownGraph (Nat.card H)) ⊕g
      (sigmaGraph fun _ : Fin (type2CosetCount H) ↦ cocktailPartyGraph (Nat.card H / 2))) ⊕g
      (sigmaGraph fun _ : Fin (type3CosetCount H) ↦
        type3ComponentGraph (Nat.card H) (twoTorsionCard H)) ≃g
      subgroupSumGraph G H := by
  let e1 : Fin (type1CosetCount H / 2) ≃ Type1CosetPair H :=
    (Finite.equivFinOfCardEq (natCard_type1CosetPair H)).symm
  let e2 : Fin (type2CosetCount H) ≃ {q : G ⧸ H // IsType2Coset H q} :=
    (Finite.equivFinOfCardEq (type2CosetCount_def H).symm).symm
  let e3 : Fin (type3CosetCount H) ≃ {q : G ⧸ H // IsType3Coset H q} :=
    (Finite.equivFinOfCardEq (type3CosetCount_def H).symm).symm
  let iso1 : (sigmaGraph fun _ : Fin (type1CosetCount H / 2) ↦ crownGraph (Nat.card H)) ≃g
      sigmaGraph (fun p : Type1CosetPair H ↦ subgroupComponentFamily H (.inl (.inl p))) :=
    sigmaGraphCongrIso e1 fun _ ↦ Iso.refl
  let iso2 : (sigmaGraph fun _ : Fin (type2CosetCount H) ↦
      cocktailPartyGraph (Nat.card H / 2)) ≃g
      sigmaGraph (fun q : {q : G ⧸ H // IsType2Coset H q} ↦
        subgroupComponentFamily H (.inl (.inr q))) :=
    sigmaGraphCongrIso e2 fun _ ↦ Iso.refl
  let iso3 : (sigmaGraph fun _ : Fin (type3CosetCount H) ↦
      type3ComponentGraph (Nat.card H) (twoTorsionCard H)) ≃g
      sigmaGraph (fun q : {q : G ⧸ H // IsType3Coset H q} ↦ subgroupComponentFamily H (.inr q)) :=
    sigmaGraphCongrIso e3 fun _ ↦ Iso.refl
  let leftSum := sigmaGraphSumIso (fun c : Type1CosetPair H ⊕ {q : G ⧸ H // IsType2Coset H q} ↦
    subgroupComponentFamily H (.inl c))
  let topSum := sigmaGraphSumIso (subgroupComponentFamily H)
  exact (Iso.sumCongr (Iso.sumCongr iso1 iso2) iso3).trans
    ((Iso.sumCongr leftSum.symm Iso.refl).trans (topSum.symm.trans (subgroupSumGraphIso H)))

/-! ### 4. Connected components of the extended subgroup sum graph -/

private lemma connected_completeBipartiteGraph_fin {k : ℕ} (hk : 1 ≤ k) :
    (completeBipartiteGraph (Fin k) (Fin k)).Connected := by
  let i0 : Fin k := ⟨0, hk⟩
  have hne : Nonempty (Fin k ⊕ Fin k) := ⟨.inl i0⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := hne }
  rcases u with i | i <;> rcases v with j | j
  · exact Reachable.trans
      (Adj.reachable (by simp : (completeBipartiteGraph _ _).Adj (.inl i) (.inr i0)))
      (Adj.reachable (by simp : (completeBipartiteGraph _ _).Adj (.inr i0) (.inl j)))
  · exact Adj.reachable (by simp)
  · exact Adj.reachable (by simp)
  · exact Reachable.trans
      (Adj.reachable (by simp : (completeBipartiteGraph _ _).Adj (.inr i) (.inl i0)))
      (Adj.reachable (by simp : (completeBipartiteGraph _ _).Adj (.inl i0) (.inr j)))

private lemma connected_top_fin {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin k)).Connected := by
  let i0 : Fin k := ⟨0, hk⟩
  have hne : Nonempty (Fin k) := ⟨i0⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := hne }
  by_cases h : u = v
  · subst h; exact Reachable.refl _
  · exact Adj.reachable (by simp [h])

private lemma sigmaGraph_walk_proj {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) {x y : Σ i, W i} (w : (sigmaGraph F).Walk x y) :
    ∃ h : x.1 = y.1, (F x.1).Reachable x.2 (h ▸ y.2) := by
  induction w with
  | nil => exact ⟨rfl, Reachable.refl _⟩
  | @cons u v z huv _ ih =>
    obtain ⟨huv1, hadj⟩ := (sigmaGraph_adj_iff F u v).mp huv
    obtain ⟨hvz1, hreach⟩ := ih
    rcases u with ⟨i, u₂⟩
    rcases v with ⟨j, v₂⟩
    rcases z with ⟨l, z₂⟩
    dsimp at huv1 hvz1 hadj hreach
    subst huv1 hvz1
    exact ⟨rfl, (Adj.reachable hadj).trans hreach⟩

private lemma sigmaGraph_walk_lift {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) (i : ι) {u v : W i} (w : (F i).Walk u v) :
    (sigmaGraph F).Reachable ⟨i, u⟩ ⟨i, v⟩ := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    exact (Adj.reachable ((sigmaGraph_adj_mk_mk F a b).mpr hab)).trans ih

private lemma sigmaGraph_reachable_iff {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) (x y : Σ i, W i) :
    (sigmaGraph F).Reachable x y ↔ ∃ h : x.1 = y.1, (F x.1).Reachable x.2 (h ▸ y.2) := by
  constructor
  · rintro ⟨w⟩
    exact sigmaGraph_walk_proj F w
  · rintro ⟨h, ⟨w⟩⟩
    rcases x with ⟨i, u⟩
    rcases y with ⟨j, v⟩
    dsimp at h w
    subst h
    exact sigmaGraph_walk_lift F i w

/-- If every fiber graph `F i` is connected, the connected components of `sigmaGraph F` are in
bijection with the index type `ι`. -/
noncomputable def connectedComponentSigmaGraphEquiv {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) (hconn : ∀ i, (F i).Connected) :
    (sigmaGraph F).ConnectedComponent ≃ ι := by
  have hnonempty : ∀ i, Nonempty (W i) := fun i ↦ (hconn i).nonempty
  refine Equiv.ofBijective
    (ConnectedComponent.lift (fun x ↦ x.1) fun x y w _ ↦
      (sigmaGraph_walk_proj F w).1)
    ⟨?_, ?_⟩
  · refine ConnectedComponent.ind₂ fun x y h ↦ ?_
    simp only [ConnectedComponent.lift_mk] at h
    rcases x with ⟨i, u⟩
    rcases y with ⟨j, v⟩
    dsimp at h
    subst h
    exact ConnectedComponent.sound
      ((sigmaGraph_reachable_iff F ⟨i, u⟩ ⟨i, v⟩).mpr ⟨rfl, (hconn i).preconnected u v⟩)
  · intro i
    exact ⟨(sigmaGraph F).connectedComponentMk ⟨i, Classical.choice (hnonempty i)⟩, rfl⟩

/-- **Theorem 3.2 (a)** (Connected component count):
For any finite abelian group $G$ and subgroup $H \le G$ with $|G / H| = m$, the extended subgroup
sum graph $\Gamma^+_{G,H}$ has $(m + s(G / H)) / 2$ connected components. -/
theorem natCard_connectedComponent_extendedSubgroupSumGraph :
    Nat.card (extendedSubgroupSumGraph G H).ConnectedComponent =
      (Nat.card (G ⧸ H) + twoTorsionCard (G ⧸ H)) / 2 := by
  have hk : 1 ≤ Nat.card H := Nat.card_pos
  have hconn : ∀ c : ExtendedComponentIndex H, (extendedComponentFamily H c).Connected := by
    rintro (p | q)
    · exact connected_completeBipartiteGraph_fin hk
    · exact connected_top_fin hk
  have hiso : (extendedModelGraph G H).ConnectedComponent ≃
      (extendedSubgroupSumGraph G H).ConnectedComponent :=
    Iso.connectedComponentEquiv (extendedSubgroupSumGraphIso H)
  rw [← Nat.card_congr hiso, extendedModelGraph_def,
    Nat.card_congr (connectedComponentSigmaGraphEquiv (extendedComponentFamily H) hconn),
    Nat.card_sum, natCard_type1CosetPair, ← twoTorsionCard_def]
  have hm := type1_add_type2_add_type3 H
  have hs := type2_add_type3_eq_twoTorsionCard H
  have hdvd := two_dvd_type1CosetCount H
  omega

/-- Furthermore, $2 \mid (|G / H| + s(G / H))$. -/
theorem two_dvd_card_quotient_add_twoTorsionCard :
    2 ∣ Nat.card (G ⧸ H) + twoTorsionCard (G ⧸ H) := by
  have hm := type1_add_type2_add_type3 H
  have hs := type2_add_type3_eq_twoTorsionCard H
  obtain ⟨d, hd⟩ := two_dvd_type1CosetCount H
  exact ⟨d + twoTorsionCard (G ⧸ H), by omega⟩

end DecompositionProof

end Papers.arxiv_2111_05748
