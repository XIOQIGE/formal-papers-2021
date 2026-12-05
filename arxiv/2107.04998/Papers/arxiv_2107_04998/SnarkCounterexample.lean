module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moharram N. Iradmusa, "Counterexamples to a
   conjecture on matching Kneser graphs", arXiv:2107.04998, https://arxiv.org/abs/2107.04998.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Papers.arxiv_2107_04998.MatchingKneser

import PaperLib.Combinatorics.EdgeColoring.Vizing
import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
import PaperLib.Combinatorics.GraphFactor.CubicMatching
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Set.Card

/-!
# Snarks as Counterexamples to the Alishahi–Hajiabolhassan Conjecture

This module formalizes the counterexample proof of Moharram N. Iradmusa, *"Counterexamples to a
conjecture on matching Kneser graphs"* (`arXiv:2107.04998`), showing that every finite snark
refutes the Alishahi–Hajiabolhassan conjecture.

## Main declarations

- `Papers.arxiv_2107_04998.IsSnark`, `Papers.arxiv_2107_04998.isSnark_iff_isRegularOfDegree`,
  `Papers.arxiv_2107_04998.IsSnark.congr`: Gardner's definition of a snark — a connected,
  bridgeless, cubic (`∀ v, (G.neighborSet v).ncard = 3`) simple graph with chromatic index
  `G.lineGraph.chromaticNumber = 4` — together with its `IsRegularOfDegree 3` bridge and
  isomorphism invariance.
- `Papers.arxiv_2107_04998.IsSnark.two_le_half_card`,
  `Papers.arxiv_2107_04998.IsSnark.ncard_edgeSet_eq`,
  `Papers.arxiv_2107_04998.IsSnark.exists_isPerfectMatching`,
  `Papers.arxiv_2107_04998.IsSnark.exists_matchingFinset`: even order $2r$ ($r \ge 2$), edge
  count $3r \ge 6$, and existence of a perfect matching (via Petersen's theorem,
  `PaperLib.Combinatorics.GraphFactor.CubicMatching`).
- `Papers.arxiv_2107_04998.IsSnark.matchingExtremalNumber_le`,
  `Papers.arxiv_2107_04998.IsSnark.le_matchingExtremalNumber`,
  `Papers.arxiv_2107_04998.IsSnark.matchingExtremalNumber_eq`: for a finite snark of order `2r`,
  $\mathrm{ex}(G, rK_2) = |E(G)| - 3$, proved from Schönberger's theorem (upper bound) and deleting
  the three edges incident to an arbitrary vertex (lower bound).
- `Papers.arxiv_2107_04998.IsSnark.not_disjoint_of_isMatchingSet_card`,
  `Papers.arxiv_2107_04998.IsSnark.matchingKneserGraph_eq_bot`,
  `Papers.arxiv_2107_04998.IsSnark.chromaticNumber_matchingKneserGraph_eq_one`,
  `Papers.arxiv_2107_04998.IsSnark.ncard_edgeSet_sub_matchingExtremalNumber_eq_three`,
  `Papers.arxiv_2107_04998.IsSnark.counterexample_alishahiHajiabolhassan`: no two perfect
  matchings of a snark are edge-disjoint (otherwise their complement is a third $1$-factor, giving
  $\chi'(G) \le 3$), so $\mathrm{KG}(G, rK_2)$ is edgeless and nonempty, hence
  $\chi(\mathrm{KG}(G, rK_2)) = 1 \ne 3 = |E(G)| - \mathrm{ex}(G, rK_2)$.

## Source correspondence

- `main.tex` line 43 (`arXiv:2107.04998`, snark counterexample
  argument).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04998

open SimpleGraph

section SnarkDefinition

variable {V W : Type*}

/-- A simple graph `G` is a **snark** (Gardner 1976) if it is connected, bridgeless, cubic
(`∀ v, (G.neighborSet v).ncard = 3`), and has chromatic index `G.lineGraph.chromaticNumber = 4`. -/
@[expose]
def IsSnark (G : SimpleGraph V) : Prop :=
  G.Connected ∧ (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) ∧
    (∀ v : V, (G.neighborSet v).ncard = 3) ∧ G.lineGraph.chromaticNumber = 4

/-- Definitional expansion of `IsSnark`. -/
theorem isSnark_def (G : SimpleGraph V) :
    IsSnark G = (G.Connected ∧ (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) ∧
      (∀ v : V, (G.neighborSet v).ncard = 3) ∧ G.lineGraph.chromaticNumber = 4) :=
  rfl

/-- Logical characterization of `IsSnark`. -/
@[simp, grind =]
theorem isSnark_iff {G : SimpleGraph V} :
    IsSnark G ↔ G.Connected ∧ (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) ∧
      (∀ v : V, (G.neighborSet v).ncard = 3) ∧ G.lineGraph.chromaticNumber = 4 :=
  Iff.rfl

/-- Every snark is connected. -/
theorem IsSnark.connected {G : SimpleGraph V} (h : IsSnark G) : G.Connected := h.1

/-- Every snark is bridgeless. -/
theorem IsSnark.not_isBridge {G : SimpleGraph V} (h : IsSnark G) :
    ∀ e ∈ G.edgeSet, ¬ G.IsBridge e :=
  h.2.1

/-- Every vertex of a snark has `Set.ncard` neighbor count `3`. -/
theorem IsSnark.ncard_neighborSet {G : SimpleGraph V} (h : IsSnark G) :
    ∀ v : V, (G.neighborSet v).ncard = 3 :=
  h.2.2.1

/-- Every snark has chromatic index `4`. -/
theorem IsSnark.chromaticNumber_lineGraph {G : SimpleGraph V} (h : IsSnark G) :
    G.lineGraph.chromaticNumber = 4 :=
  h.2.2.2

/-- A locally finite graph is `IsSnark` iff it is connected, bridgeless, `3`-regular, and has
chromatic index `4`. -/
theorem isSnark_iff_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite] :
    IsSnark G ↔ G.Connected ∧ (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) ∧
      G.IsRegularOfDegree 3 ∧ G.lineGraph.chromaticNumber = 4 := by
  simp only [isSnark_iff, IsRegularOfDegree, ← G.ncard_neighborSet]

/-- Every locally finite snark is `3`-regular (`G.IsRegularOfDegree 3`). -/
theorem IsSnark.isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite] (h : IsSnark G) :
    G.IsRegularOfDegree 3 :=
  (isSnark_iff_isRegularOfDegree.mp h).2.2.1

private def lineGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.lineGraph ≃g H.lineGraph where
  toEquiv :=
    { toFun := fun f ↦ ⟨Sym2.map e f.1, e.map_mem_edgeSet_iff.mpr f.2⟩
      invFun := fun g ↦ ⟨Sym2.map e.symm g.1, e.symm.map_mem_edgeSet_iff.mpr g.2⟩
      left_inv := fun f ↦ Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun g ↦ Subtype.ext (by simp [Sym2.map_map]) }
  map_rel_iff' {f₁ f₂} := by
    simp only [lineGraph_adj_iff_exists, ne_eq, Subtype.ext_iff, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hne, w, hw₁, hw₂⟩
      refine ⟨fun h ↦ hne (congrArg (Sym2.map e) h), e.symm w, ?_, ?_⟩
      · rcases f₁ with ⟨e₁, he₁⟩
        induction e₁ using Sym2.ind with | _ a b =>
        rw [Sym2.map_mk, Sym2.mem_iff] at hw₁
        rcases hw₁ with rfl | rfl <;> simp
      · rcases f₂ with ⟨e₂, he₂⟩
        induction e₂ using Sym2.ind with | _ a b =>
        rw [Sym2.map_mk, Sym2.mem_iff] at hw₂
        rcases hw₂ with rfl | rfl <;> simp
    · rintro ⟨hne, v, hv₁, hv₂⟩
      refine ⟨fun h ↦ hne (Sym2.map.injective e.injective h), e v, ?_, ?_⟩
      · exact Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩
      · exact Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩

/-- `IsSnark` is invariant under graph isomorphism. -/
theorem IsSnark.congr {G : SimpleGraph V} {H : SimpleGraph W} (hG : IsSnark G) (e : G ≃g H) :
    IsSnark H := by
  refine ⟨e.connected_iff.mp hG.connected, fun f hf_mem hf ↦ ?_, fun w ↦ ?_, ?_⟩
  · induction f using Sym2.ind with | _ w₁ w₂ =>
    refine hG.not_isBridge s(e.symm w₁, e.symm w₂) (e.symm.map_mem_edgeSet_iff.mpr hf_mem) ?_
    rw [isBridge_iff] at hf ⊢
    rintro ⟨p⟩
    apply hf
    have htrans : ∀ e' ∈ p.edges, e' ∈ G.edgeSet := by
      intro e' he
      have hsub := p.edges_subset_edgeSet he
      rw [edgeSet_deleteEdges] at hsub
      exact hsub.1
    let pG : G.Walk (e.symm w₁) (e.symm w₂) := p.transfer G htrans
    let pH : H.Walk (e (e.symm w₁)) (e (e.symm w₂)) := pG.map e.toHom
    have hpH_sub : ∀ e' ∈ pH.edges, e' ∈ (H.deleteEdges {s(w₁, w₂)}).edgeSet := by
      intro e' he'
      rw [edgeSet_deleteEdges]
      obtain ⟨e₀, he₀, rfl⟩ := by simpa [pH, Walk.edges_map] using he'
      have he₀_p : e₀ ∈ p.edges := by rwa [Walk.edges_transfer] at he₀
      have he₀_del := p.edges_subset_edgeSet he₀_p
      rw [edgeSet_deleteEdges] at he₀_del
      refine ⟨e.map_mem_edgeSet_iff.mpr he₀_del.1, fun hmem ↦ he₀_del.2 ?_⟩
      rw [Set.mem_singleton_iff] at hmem ⊢
      have hmap : Sym2.map e s(e.symm w₁, e.symm w₂) = s(w₁, w₂) := by simp
      rw [← hmap] at hmem
      exact Sym2.map.injective e.injective hmem
    have hpH' : (H.deleteEdges {s(w₁, w₂)}).Walk (e (e.symm w₁)) (e (e.symm w₂)) :=
      pH.transfer _ hpH_sub
    rw [e.apply_symm_apply, e.apply_symm_apply] at hpH'
    exact ⟨hpH'⟩
  · obtain ⟨v, rfl⟩ := e.surjective w
    have heq : H.neighborSet (e v) = e '' G.neighborSet v := by
      ext y
      simp only [mem_neighborSet, Set.mem_image]
      constructor
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        simpa using (e.map_adj_iff (v := v) (w := e.symm y)).mp (by simpa using hy)
      · rintro ⟨x, hx, rfl⟩
        exact e.map_adj_iff.mpr hx
    rw [heq, Set.ncard_image_of_injective _ e.injective]
    exact hG.ncard_neighborSet v
  · rw [← chromaticNumber_congr (lineGraphIso e)]
    exact hG.chromaticNumber_lineGraph

end SnarkDefinition

section SnarkOrderAndMatching

variable {V : Type*}

/-- Every finite snark has even order `2 * r` with `2 ≤ r`. -/
theorem IsSnark.two_le_half_card [Finite V] {G : SimpleGraph V} (hG : IsSnark G) :
    ∃ r : ℕ, 2 ≤ r ∧ Nat.card V = 2 * r := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨r, hr⟩ := even_card_of_forall_ncard_neighborSet_odd hG.ncard_neighborSet (by decide)
  have h2r : Nat.card V = 2 * r := by
    rw [Nat.card_eq_fintype_card, hr, two_mul]
  obtain ⟨v₀⟩ := hG.connected.nonempty
  have hv₀_not : v₀ ∉ G.neighborSet v₀ := fun h ↦ G.loopless.irrefl v₀ h
  have hcard_ins : (insert v₀ (G.neighborSet v₀)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem hv₀_not (Set.toFinite _), hG.ncard_neighborSet v₀]
  have hle4 : 4 ≤ Nat.card V := by
    rw [← hcard_ins, ← Set.ncard_univ (α := V)]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  exact ⟨r, by omega, h2r⟩

/-- A finite snark of order `2 * r` has `3 * r` edges (and at least `6` edges). -/
theorem IsSnark.ncard_edgeSet_eq [Finite V] {G : SimpleGraph V} {r : ℕ} (hG : IsSnark G)
    (hcard : Nat.card V = 2 * r) : G.edgeSet.ncard = 3 * r := by
  classical
  have := Fintype.ofFinite V
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, G.degree v = 3 := fun v ↦ by
    rw [← G.ncard_neighborSet]
    exact hG.ncard_neighborSet v
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hcard' : Fintype.card V = 2 * r := Nat.card_eq_fintype_card.symm.trans hcard
  rw [hcard'] at hsum
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- Every finite snark has `6 ≤ G.edgeSet.ncard`. -/
theorem IsSnark.six_le_ncard_edgeSet [Finite V] {G : SimpleGraph V} (hG : IsSnark G) :
    6 ≤ G.edgeSet.ncard := by
  obtain ⟨r, hr, hcard⟩ := hG.two_le_half_card
  rw [hG.ncard_edgeSet_eq hcard]
  omega

/-- **Petersen's theorem (1891)** specialized to snarks: every finite snark admits a perfect
matching. -/
theorem IsSnark.exists_isPerfectMatching [Finite V] {G : SimpleGraph V} (hG : IsSnark G) :
    ∃ M : G.Subgraph, M.IsPerfectMatching :=
  exists_isPerfectMatching_of_bridgeless_of_ncard hG.ncard_neighborSet hG.not_isBridge

private lemma matchingFinset_of_isPerfectMatching [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hcard : Nat.card V = 2 * r) {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    ∃ E : Finset (Sym2 V), G.IsMatchingSet (E : Set (Sym2 V)) ∧ E.card = r ∧
      (E : Set (Sym2 V)) = M.edgeSet := by
  classical
  have := Fintype.ofFinite V
  let E : Finset (Sym2 V) := M.coe.edgeFinset.image (Sym2.map M.hom)
  have hE_coe : (E : Set (Sym2 V)) = M.edgeSet := by
    rw [Finset.coe_image, M.coe.coe_edgeFinset, ← M.image_coe_edgeSet_coe]
    rfl
  have hE_match : G.IsMatchingSet (E : Set (Sym2 V)) := by
    rw [hE_coe]
    exact hM.1.isMatchingSet_edgeSet
  have hcov : edgeMatchingVerts E = Finset.univ := by
    ext v
    simp only [mem_edgeMatchingVerts_iff, Finset.mem_univ, iff_true]
    obtain ⟨w, hw, -⟩ := (Subgraph.isPerfectMatching_iff.mp hM) v
    have heE : s(v, w) ∈ E := by
      rw [← Finset.mem_coe, hE_coe]
      exact M.mem_edgeSet.mpr hw
    exact ⟨s(v, w), heE, Sym2.mem_mk_left v w⟩
  have hverts_card : (edgeMatchingVerts E).card = 2 * r := by
    rw [hcov, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  have hE_card : E.card = r := by
    have h2 := hE_match.card_edgeMatchingVerts
    omega
  exact ⟨E, hE_match, hE_card, hE_coe⟩

/-- Every finite snark of order `2 * r` admits an `r`-matching `Finset (Sym2 V)`. -/
theorem IsSnark.exists_matchingFinset [Finite V] {G : SimpleGraph V} {r : ℕ} (hG : IsSnark G)
    (hcard : Nat.card V = 2 * r) :
    ∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = r := by
  obtain ⟨S, hS⟩ := hG.exists_isPerfectMatching
  obtain ⟨E, hE, hEcard, -⟩ := matchingFinset_of_isPerfectMatching hcard hS
  exact ⟨E, hE, hEcard⟩

end SnarkOrderAndMatching

section ExtremalNumberAndKneser

variable {V : Type*}

private lemma subset_pair_of_card_le_two {α : Type*} [Nonempty α]
    (s : Finset α) (hs : s.card ≤ 2) : ∃ a b : α, ∀ x ∈ s, x = a ∨ x = b := by
  classical
  by_cases h0 : s.card = 0
  · obtain ⟨a⟩ := (inferInstance : Nonempty α)
    exact ⟨a, a, fun x hx ↦ absurd hx (Finset.card_eq_zero.mp h0 ▸ Finset.notMem_empty x)⟩
  · by_cases h1 : s.card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      exact ⟨a, a, fun x hx ↦ Or.inl (Finset.mem_singleton.mp (ha ▸ hx))⟩
    · have h2 : s.card = 2 := by omega
      obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp h2
      exact ⟨a, b, fun x hx ↦ by
        rw [hab, Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx⟩

/-- Upper bound $\mathrm{ex}(G, rK_2) \le |E(G)| - 3$ for a finite snark of order `2 * r`, derived
from Schönberger's $2$-edge avoidance theorem (`exists_isPerfectMatching_avoiding_two_of_ncard`). -/
theorem IsSnark.matchingExtremalNumber_le [Finite V] {G : SimpleGraph V} {r : ℕ} (hG : IsSnark G)
    (hcard : Nat.card V = 2 * r) :
    matchingExtremalNumber G r ≤ G.edgeSet.ncard - 3 := by
  classical
  have := Fintype.ofFinite V
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨v₀⟩ := hG.connected.nonempty
  have hr : 1 ≤ r := by
    have hpos : 0 < Nat.card V := Nat.card_pos
    omega
  rw [matchingExtremalNumber_le_iff hr]
  intro H hHG hno
  by_contra! hgt
  have hdiff_le : (G.edgeSet \ H.edgeSet).ncard ≤ 2 := by
    rw [Set.ncard_sdiff (edgeSet_mono hHG)]
    omega
  let D : Finset (Sym2 V) := (G.edgeSet \ H.edgeSet).toFinset
  have hD_card : D.card ≤ 2 := by
    simpa [D, Set.ncard_eq_toFinset_card'] using hdiff_le
  have : Nonempty (Sym2 V) := ⟨s(v₀, v₀)⟩
  obtain ⟨e₁, e₂, he₁₂⟩ := subset_pair_of_card_le_two D hD_card
  obtain ⟨M, hM, he₁, he₂⟩ :=
    exists_isPerfectMatching_avoiding_two_of_ncard hG.ncard_neighborSet hG.not_isBridge e₁ e₂
  obtain ⟨E, hE_match, hE_card, hE_coe⟩ := matchingFinset_of_isPerfectMatching hcard hM
  apply hno
  refine ⟨E, ⟨fun e he ↦ ?_, hE_match.2⟩, hE_card⟩
  have heM : e ∈ M.edgeSet := hE_coe ▸ he
  have heG : e ∈ G.edgeSet := M.edgeSet_subset heM
  by_contra heH
  have heD : e ∈ D := Set.mem_toFinset.mpr ⟨heG, heH⟩
  rcases he₁₂ e heD with rfl | rfl
  · exact he₁ heM
  · exact he₂ heM

/-- Lower bound $|E(G)| - 3 \le \mathrm{ex}(G, rK_2)$ for a finite snark of order `2 * r`,
obtained by deleting the three edges incident to an arbitrary vertex. -/
theorem IsSnark.le_matchingExtremalNumber [Finite V] {G : SimpleGraph V} {r : ℕ} (hG : IsSnark G)
    (hcard : Nat.card V = 2 * r) :
    G.edgeSet.ncard - 3 ≤ matchingExtremalNumber G r := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v₀⟩ := hG.connected.nonempty
  let S : Set (Sym2 V) := { e ∈ G.edgeSet | v₀ ∈ e }
  let H : SimpleGraph V := G.deleteEdges S
  have hHG : H ≤ G := G.deleteEdges_le S
  have hS_sub : S ⊆ G.edgeSet := fun _ he ↦ he.1
  have hS_card : S.ncard = 3 := by
    let f : G.neighborSet v₀ → Sym2 V := fun w ↦ s(v₀, w.1)
    have hfinj : Function.Injective f := by
      intro w₁ w₂ hw
      dsimp only [f] at hw
      rw [Sym2.eq_iff] at hw
      rcases hw with ⟨_, h⟩ | ⟨_, h⟩
      · exact Subtype.ext h
      · exact absurd h.symm (G.ne_of_adj w₁.2)
    have hrange : Set.range f = S := by
      ext e
      simp only [Set.mem_range, Subtype.exists, mem_neighborSet, S, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw, Sym2.mem_mk_left v₀ w⟩
      · rintro ⟨heG, hv₀⟩
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv₀
        exact ⟨w, heG, rfl⟩
    rw [← hrange, Set.ncard_range_of_injective hfinj, Nat.card_coe_set_eq,
      hG.ncard_neighborSet v₀]
  have hH_card : H.edgeSet.ncard = G.edgeSet.ncard - 3 := by
    rw [edgeSet_deleteEdges, Set.ncard_sdiff hS_sub, hS_card]
  have hno : ¬ H.HasMatchingOfSize r := by
    rintro ⟨M, hM, hMcard⟩
    have hverts_card : (edgeMatchingVerts M).card = Fintype.card V := by
      rw [hM.card_edgeMatchingVerts, hMcard, ← hcard, Nat.card_eq_fintype_card]
    have hv₀_mem : v₀ ∈ edgeMatchingVerts M := by
      rw [Finset.eq_univ_of_card (edgeMatchingVerts M) hverts_card]
      exact Finset.mem_univ v₀
    obtain ⟨e, heM, hv₀e⟩ := mem_edgeMatchingVerts_iff.mp hv₀_mem
    have heH := hM.1 heM
    rw [edgeSet_deleteEdges] at heH
    exact heH.2 ⟨heH.1, hv₀e⟩
  exact hH_card ▸ ncard_edgeSet_le_matchingExtremalNumber_of_not_hasMatchingOfSize hHG hno

/-- Exact matching extremal number of a finite snark of order `2 * r`:
$\mathrm{ex}(G, rK_2) = |E(G)| - 3$. -/
theorem IsSnark.matchingExtremalNumber_eq [Finite V] {G : SimpleGraph V} {r : ℕ} (hG : IsSnark G)
    (hcard : Nat.card V = 2 * r) :
    matchingExtremalNumber G r = G.edgeSet.ncard - 3 :=
  le_antisymm (hG.matchingExtremalNumber_le hcard) (hG.le_matchingExtremalNumber hcard)

/-- Since a snark has chromatic index `4`, no two perfect matchings of `G` can be edge-disjoint
(otherwise their complement would be a third $1$-factor, giving a proper $3$-edge-coloring). -/
theorem IsSnark.not_disjoint_of_isMatchingSet_card [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hG : IsSnark G) (hcard : Nat.card V = 2 * r) {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : G.IsMatchingSet (M₁ : Set (Sym2 V))) (hcard₁ : M₁.card = r)
    (hM₂ : G.IsMatchingSet (M₂ : Set (Sym2 V))) (hcard₂ : M₂.card = r) :
    ¬ Disjoint M₁ M₂ := by
  classical
  have := Fintype.ofFinite V
  intro hdisj
  have hcov₁ : edgeMatchingVerts M₁ = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [hM₁.card_edgeMatchingVerts, hcard₁, ← hcard, Nat.card_eq_fintype_card])
  have hcov₂ : edgeMatchingVerts M₂ = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [hM₂.card_edgeMatchingVerts, hcard₂, ← hcard, Nat.card_eq_fintype_card])
  let c : G.EdgeLabeling (Fin 3) := fun e ↦
    if e.1 ∈ M₁ then 0 else if e.1 ∈ M₂ then 1 else 2
  have hc : G.IsProperEdgeColoring c := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    let e₁ : Sym2 V := s(v, w₁)
    let e₂ : Sym2 V := s(v, w₂)
    have h₁_ne : v ≠ w₁ := G.ne_of_adj h₁
    have h₂_ne : v ≠ w₂ := G.ne_of_adj h₂
    have uniq_of_match : ∀ {M : Finset (Sym2 V)}, G.IsMatchingSet (M : Set (Sym2 V)) →
        e₁ ∈ M → e₂ ∈ M → w₁ = w₂ := by
      intro M hM he₁ he₂
      by_contra hne
      have he_ne : e₁ ≠ e₂ := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne h
        · exact h₁_ne h.symm
      have hdisj_v := hM.2 he₁ he₂ he_ne
      exact Set.disjoint_left.mp hdisj_v (Sym2.mem_mk_left v w₁) (Sym2.mem_mk_left v w₂)
    by_cases he₁M₁ : e₁ ∈ M₁
    · have hc₁ : c ⟨e₁, h₁⟩ = 0 := by simp [c, he₁M₁]
      have hc₂ : c ⟨e₂, h₂⟩ = 0 := hcol.symm.trans hc₁
      have he₂M₁ : e₂ ∈ M₁ := by
        dsimp only [c] at hc₂
        split_ifs at hc₂ with h
        · exact h
        all_goals exact absurd hc₂ (by decide)
      exact uniq_of_match hM₁ he₁M₁ he₂M₁
    · by_cases he₁M₂ : e₁ ∈ M₂
      · have hc₁ : c ⟨e₁, h₁⟩ = 1 := by simp [c, he₁M₁, he₁M₂]
        have hc₂ : c ⟨e₂, h₂⟩ = 1 := hcol.symm.trans hc₁
        have he₂M₂ : e₂ ∈ M₂ := by
          dsimp only [c] at hc₂
          split_ifs at hc₂ with h1 h2
          · exact absurd hc₂ (by decide)
          · exact h2
          · exact absurd hc₂ (by decide)
        exact uniq_of_match hM₂ he₁M₂ he₂M₂
      · have hc₁ : c ⟨e₁, h₁⟩ = 2 := by simp [c, he₁M₁, he₁M₂]
        have hc₂ : c ⟨e₂, h₂⟩ = 2 := hcol.symm.trans hc₁
        have he₂M₁ : e₂ ∉ M₁ := by
          intro h
          simp [c, h] at hc₂
        have he₂M₂ : e₂ ∉ M₂ := by
          intro h
          simp [c, he₂M₁, h] at hc₂
        by_contra hne
        have he_ne : e₁ ≠ e₂ := by
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨_, h⟩
          · exact hne h
          · exact h₁_ne h.symm
        obtain ⟨f₁, hf₁M₁, hvf₁⟩ := mem_edgeMatchingVerts_iff.mp (hcov₁ ▸ Finset.mem_univ v)
        obtain ⟨f₂, hf₂M₂, hvf₂⟩ := mem_edgeMatchingVerts_iff.mp (hcov₂ ▸ Finset.mem_univ v)
        let inc : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ v ∈ e
        have hinc_sub : inc ⊆ (G.neighborFinset v).image fun w ↦ s(v, w) := by
          intro e he
          obtain ⟨heG, hve⟩ := Finset.mem_filter.mp he
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
          exact Finset.mem_image.mpr
            ⟨w, (G.mem_neighborFinset v w).mpr (G.mem_edgeFinset.mp heG), rfl⟩
        have hinc_le : inc.card ≤ 3 := by
          calc
            inc.card ≤ ((G.neighborFinset v).image fun w ↦ s(v, w)).card :=
              Finset.card_le_card hinc_sub
            _ ≤ (G.neighborFinset v).card := Finset.card_image_le
            _ = 3 := by
              have hdeg : (G.neighborFinset v).card = (G.neighborSet v).ncard :=
                (G.card_neighborFinset_eq_degree v).trans (G.ncard_neighborSet v).symm
              exact hdeg.trans (hG.ncard_neighborSet v)
        have hf₁_inc : f₁ ∈ inc :=
          Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (hM₁.1 hf₁M₁), hvf₁⟩
        have hf₂_inc : f₂ ∈ inc :=
          Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (hM₂.1 hf₂M₂), hvf₂⟩
        have he₁_inc : e₁ ∈ inc :=
          Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr h₁, Sym2.mem_mk_left v w₁⟩
        have he₂_inc : e₂ ∈ inc :=
          Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr h₂, Sym2.mem_mk_left v w₂⟩
        have hf₁₂ : f₁ ≠ f₂ := fun heq ↦
          Finset.disjoint_left.mp hdisj hf₁M₁ (heq ▸ hf₂M₂)
        have hf₁e₁ : f₁ ≠ e₁ := fun heq ↦ he₁M₁ (heq ▸ hf₁M₁)
        have hf₁e₂ : f₁ ≠ e₂ := fun heq ↦ he₂M₁ (heq ▸ hf₁M₁)
        have hf₂e₁ : f₂ ≠ e₁ := fun heq ↦ he₁M₂ (heq ▸ hf₂M₂)
        have hf₂e₂ : f₂ ≠ e₂ := fun heq ↦ he₂M₂ (heq ▸ hf₂M₂)
        have hsub4 : ({f₁, f₂, e₁, e₂} : Finset (Sym2 V)) ⊆ inc := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({f₁, f₂, e₁, e₂} : Finset (Sym2 V)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [he_ne]
          · simp [hf₂e₁, hf₂e₂]
          · simp [hf₁₂, hf₁e₁, hf₁e₂]
        have h4le : 4 ≤ inc.card := hcard4 ▸ Finset.card_le_card hsub4
        omega
  have hcol3 : G.lineGraph.Colorable 3 :=
    colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr ⟨c, hc⟩
  have hle3 : G.lineGraph.chromaticNumber ≤ 3 := by
    simpa using hcol3.chromaticNumber_le
  rw [hG.chromaticNumber_lineGraph] at hle3
  exact absurd hle3 (by decide)

/-- The matching Kneser graph $\mathrm{KG}(G, rK_2)$ of any finite snark `G` of order `2 * r` is
edgeless (`⊥`). -/
theorem IsSnark.matchingKneserGraph_eq_bot [Finite V] {G : SimpleGraph V} {r : ℕ} (hG : IsSnark G)
    (hcard : Nat.card V = 2 * r) :
    matchingKneserGraph G r = ⊥ := by
  have hr : 1 ≤ r := by
    have hpos : 0 < Nat.card V := Nat.card_pos_iff.mpr ⟨hG.connected.nonempty, ‹Finite V›⟩
    omega
  ext M N
  simp only [matchingKneserGraph_adj_iff_disjoint G hr, bot_adj, iff_false]
  exact hG.not_disjoint_of_isMatchingSet_card hcard M.2.1 M.2.2 N.2.1 N.2.2

/-- The matching Kneser graph $\mathrm{KG}(G, rK_2)$ of any finite snark `G` of order `2 * r` has
chromatic number `1`. -/
theorem IsSnark.chromaticNumber_matchingKneserGraph_eq_one [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hG : IsSnark G) (hcard : Nat.card V = 2 * r) :
    (matchingKneserGraph G r).chromaticNumber = 1 := by
  obtain ⟨M, hM, hMcard⟩ := hG.exists_matchingFinset hcard
  have : Nonempty { M : Finset (Sym2 V) // G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = r } :=
    ⟨⟨M, hM, hMcard⟩⟩
  rw [hG.matchingKneserGraph_eq_bot hcard, chromaticNumber_bot]

/-- For any finite snark `G` of order `2 * r`, $|E(G)| - \mathrm{ex}(G, rK_2) = 3$. -/
theorem IsSnark.ncard_edgeSet_sub_matchingExtremalNumber_eq_three [Finite V] {G : SimpleGraph V}
    {r : ℕ} (hG : IsSnark G) (hcard : Nat.card V = 2 * r) :
    G.edgeSet.ncard - matchingExtremalNumber G r = 3 := by
  have h6 : 6 ≤ G.edgeSet.ncard := hG.six_le_ncard_edgeSet
  rw [hG.matchingExtremalNumber_eq hcard]
  omega

/-- **Main counterexample theorem (Iradmusa 2021)**: every finite snark `G` of order `2 * r`
satisfies `2 ≤ r`, `G.Connected`, and
$\chi(\mathrm{KG}(G, rK_2)) = 1 \ne 3 = |E(G)| - \mathrm{ex}(G, rK_2)$,
disproving the Alishahi–Hajiabolhassan conjecture. -/
theorem IsSnark.counterexample_alishahiHajiabolhassan [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hG : IsSnark G) (hcard : Nat.card V = 2 * r) :
    (matchingKneserGraph G r).chromaticNumber ≠
      ((G.edgeSet.ncard - matchingExtremalNumber G r : ℕ) : ℕ∞) := by
  rw [hG.chromaticNumber_matchingKneserGraph_eq_one hcard,
    hG.ncard_edgeSet_sub_matchingExtremalNumber_eq_three hcard]
  decide

end ExtremalNumberAndKneser

end Papers.arxiv_2107_04998
