module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith, "On
   the length of L-Grundy sequences", arXiv:2108.12264, https://arxiv.org/abs/2108.12264.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.LGrundy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# L-Grundy Domination Number of Cycles and Cycles with a Leaf

Formalization of Section 3.2 of Rebekah Herrman and Stephen G. Z. Smith, *On the length of
L-Grundy sequences* (`arXiv:2108.12264v1`, `main.tex`), proving
$\gamma_{\mathrm{gr}}^L(C_n) = n - 1$ for every $n \ge 3$ and $\gamma_{\mathrm{gr}}^L(G) = n$
for every $n$-vertex graph obtained by attaching a leaf to a cycle.

## Main declarations

- **Cycle sequences and L-Grundy domination number**:
  `Papers.arxiv_2108_12264.exists_isLGrundySeq_cycleGraph_avoid`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_cycleGraph`.
- **Attaching a single leaf and cycles with a leaf**:
  `Papers.arxiv_2108_12264.attachSingleLeaf`,
  `Papers.arxiv_2108_12264.cycleWithLeaf`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_attachSingleLeaf_cycleGraph`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_cycleWithLeaf`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_eq_card_of_pendant_induce_iso_cycleGraph`.

## Source correspondence

`main.tex` (`arXiv:2108.12264v1`, Section 3.2):
- `` (`exists_isLGrundySeq_cycleGraph_avoid`,
  `lGrundyDominationNumber_cycleGraph`);
- `` (`attachSingleLeaf`, `cycleWithLeaf`,
  `lGrundyDominationNumber_attachSingleLeaf_cycleGraph`,
  `lGrundyDominationNumber_cycleWithLeaf`,
  `lGrundyDominationNumber_eq_card_of_pendant_induce_iso_cycleGraph`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_12264

open SimpleGraph

/-! ### 1. L-Grundy Domination Number of Cycles -/

section Cycles

/-- Left translation by `c : Fin n` is a graph automorphism of `cycleGraph n`. -/
private def cycleGraphAddEquiv (n : ℕ) [NeZero n] (c : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv := Equiv.addLeft c
  map_rel_iff' {a b} := by
    rcases n with _ | _ | m
    · exact absurd rfl (NeZero.ne 0)
    · simp [cycleGraph_one_adj]
    · simp only [Equiv.coe_addLeft, cycleGraph_adj, add_sub_add_left_eq_sub]

private lemma cycleGraph_adj_val {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (h : (cycleGraph n).Adj u v) :
    (v.1 = u.1 + 1 ∨ (u.1 = n - 1 ∧ v.1 = 0)) ∨
      (u.1 = v.1 + 1 ∨ (v.1 = n - 1 ∧ u.1 = 0)) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with hvu | huv
  · refine Or.inl ?_
    have hv : v.1 = (u.1 + 1) % n := by
      simpa [Fin.val_add, h1] using congrArg Fin.val hvu
    by_cases hu : u.1 + 1 < n
    · exact Or.inl (by rw [hv, Nat.mod_eq_of_lt hu])
    · refine Or.inr ⟨by omega, ?_⟩
      rw [hv, show u.1 + 1 = n by omega, Nat.mod_self]
  · refine Or.inr ?_
    have hu : u.1 = (v.1 + 1) % n := by
      simpa [Fin.val_add, h1] using congrArg Fin.val huv
    by_cases hv : v.1 + 1 < n
    · exact Or.inl (by rw [hu, Nat.mod_eq_of_lt hv])
    · refine Or.inr ⟨by omega, ?_⟩
      rw [hu, show v.1 + 1 = n by omega, Nat.mod_self]

private def cycleEvenAsc (n : ℕ) : List (Fin n) :=
  (List.finRange ((n + 1) / 2)).map fun i ↦ ⟨2 * i.1, by omega⟩

private def cycleOddDesc (n : ℕ) : List (Fin n) :=
  (List.finRange (n / 2 - 1)).map fun i ↦ ⟨2 * (n / 2 - 1 - i.1) + 1, by omega⟩

private abbrev cycleBaseSeq (n : ℕ) : List (Fin n) :=
  cycleEvenAsc n ++ cycleOddDesc n

private lemma cycleBaseSeq_length {n : ℕ} (hn : 3 ≤ n) :
    (cycleBaseSeq n).length = n - 1 := by
  simp only [cycleBaseSeq, cycleEvenAsc, cycleOddDesc, List.length_append, List.length_map,
    List.length_finRange]
  omega

private lemma cycleBaseSeq_nodup (n : ℕ) : (cycleBaseSeq n).Nodup := by
  rw [cycleBaseSeq, List.nodup_append]
  refine ⟨(List.nodup_finRange _).map fun a b h ↦ ?_,
    (List.nodup_finRange _).map fun a b h ↦ ?_, ?_⟩
  · have hv := congrArg Fin.val h
    exact Fin.ext (by dsimp at hv; omega)
  · have hv := congrArg Fin.val h
    exact Fin.ext (by dsimp at hv; omega)
  · intro x hx y hy hxy
    subst hxy
    simp only [cycleEvenAsc, cycleOddDesc, List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    have hv := congrArg Fin.val (ha.trans hb.symm)
    dsimp at hv
    omega

private lemma one_notMem_cycleBaseSeq {n : ℕ} (hn : 3 ≤ n) :
    (⟨1, by omega⟩ : Fin n) ∉ cycleBaseSeq n := by
  simp only [cycleBaseSeq, cycleEvenAsc, cycleOddDesc, List.mem_append, List.mem_map,
    List.mem_finRange, true_and]
  rintro (⟨a, ha⟩ | ⟨b, hb⟩)
  · have hv := congrArg Fin.val ha
    dsimp at hv
    omega
  · have hv := congrArg Fin.val hb
    dsimp at hv
    omega

private lemma cycleBaseSeq_getElem_lt {n : ℕ} (i : ℕ) (hi : i < (n + 1) / 2) :
    ∃ hlt : 2 * i < n,
      (cycleBaseSeq n)[i]'(by
        simp [cycleBaseSeq, cycleEvenAsc, cycleOddDesc]; omega) = ⟨2 * i, hlt⟩ := by
  refine ⟨by omega, ?_⟩
  have hiE : i < (cycleEvenAsc n).length := by simpa [cycleEvenAsc] using hi
  rw [List.getElem_append_left hiE]
  simp [cycleEvenAsc]

private lemma cycleBaseSeq_getElem_ge {n : ℕ} (i : ℕ) (hge : (n + 1) / 2 ≤ i)
    (hi : i < (cycleBaseSeq n).length) :
    ∃ hlt : 2 * (n / 2 - 1 - (i - (n + 1) / 2)) + 1 < n,
      (cycleBaseSeq n)[i]'hi = ⟨2 * (n / 2 - 1 - (i - (n + 1) / 2)) + 1, hlt⟩ := by
  have hiE : (cycleEvenAsc n).length ≤ i := by simpa [cycleEvenAsc] using hge
  refine ⟨by simp [cycleEvenAsc, cycleOddDesc] at hi; omega, ?_⟩
  rw [List.getElem_append_right hiE]
  simp [cycleOddDesc, cycleEvenAsc]

private lemma cycleBaseSeq_footprint {n : ℕ} (hn : 3 ≤ n)
    (i : Fin (cycleBaseSeq n).length) :
    ((cycleGraph n).lGrundyFootprint (cycleBaseSeq n) i ∩
      ({(⟨1, by omega⟩ : Fin n)}ᶜ : Set (Fin n))).Nonempty := by
  have hn0 : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hlen : (cycleBaseSeq n).length = n - 1 := cycleBaseSeq_length hn
  by_cases hi : i.1 < (n + 1) / 2
  · obtain ⟨hlt, hget⟩ := cycleBaseSeq_getElem_lt i.1 hi
    by_cases hlast : 2 * i.1 = n - 1
    · let w : Fin n := ⟨0, by omega⟩
      refine ⟨w, (mem_lGrundyFootprint_iff ..).mpr ⟨?_, fun j hj hm ↦ ?_⟩, ?_⟩
      · rw [mem_closedNeighborSet, Fin.getElem_fin, hget]
        refine Or.inr ?_
        have hstep : (⟨2 * i.1, hlt⟩ : Fin n) + 1 = w := by
          apply Fin.ext
          simp [Fin.val_add, w, hlast, show n - 1 + 1 = n by omega]
        exact hstep ▸ (TauCeti.cycleGraph_adj_add_one hn ⟨2 * i.1, hlt⟩)
      · have hj' : j.1 < (n + 1) / 2 := lt_trans hj hi
        obtain ⟨hjlt, hjget⟩ := cycleBaseSeq_getElem_lt j.1 hj'
        rw [mem_neighborSet, Fin.getElem_fin, hjget] at hm
        have hval := cycleGraph_adj_val hn hm
        have hjlti : j.1 < i.1 := hj
        simp only [w] at hval
        omega
      · simp [Fin.ext_iff, w]
    · let w : Fin n := ⟨2 * i.1, hlt⟩
      refine ⟨w, (mem_lGrundyFootprint_iff ..).mpr ⟨?_, fun j hj hm ↦ ?_⟩, ?_⟩
      · rw [mem_closedNeighborSet, Fin.getElem_fin, hget]
        exact Or.inl rfl
      · have hj' : j.1 < (n + 1) / 2 := lt_trans hj hi
        obtain ⟨hjlt, hjget⟩ := cycleBaseSeq_getElem_lt j.1 hj'
        rw [mem_neighborSet, Fin.getElem_fin, hjget] at hm
        have hval := cycleGraph_adj_val hn hm
        have hjlti : j.1 < i.1 := hj
        simp only [w] at hval
        omega
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, w]
        omega
  · have hge : (n + 1) / 2 ≤ i.1 := by omega
    obtain ⟨hlt, hget⟩ := cycleBaseSeq_getElem_ge i.1 hge i.2
    let k : ℕ := i.1 - (n + 1) / 2
    let m : ℕ := n / 2 - 1 - k
    have hk : k < n / 2 - 1 := by omega
    have hm1 : 1 ≤ m := by dsimp [m, k]; omega
    have hmw : 2 * m < n := by omega
    let w : Fin n := ⟨2 * m, hmw⟩
    refine ⟨w, (mem_lGrundyFootprint_iff ..).mpr ⟨?_, fun j hj hm ↦ ?_⟩, ?_⟩
    · rw [mem_closedNeighborSet, Fin.getElem_fin, hget]
      refine Or.inr ?_
      have hstep : w + 1 = ⟨2 * m + 1, hlt⟩ := by
        apply Fin.ext
        rw [Fin.val_add, h1]
        exact Nat.mod_eq_of_lt hlt
      exact (hstep ▸ (TauCeti.cycleGraph_adj_add_one hn w)).symm
    · by_cases hj' : j.1 < (n + 1) / 2
      · obtain ⟨hjlt, hjget⟩ := cycleBaseSeq_getElem_lt j.1 hj'
        rw [mem_neighborSet, Fin.getElem_fin, hjget] at hm
        have hval := cycleGraph_adj_val hn hm
        simp only [w] at hval
        omega
      · have hjge : (n + 1) / 2 ≤ j.1 := by omega
        obtain ⟨hjlt, hjget⟩ := cycleBaseSeq_getElem_ge j.1 hjge j.2
        rw [mem_neighborSet, Fin.getElem_fin, hjget] at hm
        have hval := cycleGraph_adj_val hn hm
        have hjlti : j.1 < i.1 := hj
        simp only [w] at hval
        dsimp only [m, k] at hval
        omega
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff, w]
      omega

/-- Constructive cycle L-Grundy sequence avoiding a prescribed vertex `v₀ : Fin n` and keeping
every footprint intersecting `{v₀}ᶜ`. -/
theorem exists_isLGrundySeq_cycleGraph_avoid {n : ℕ} (hn : 3 ≤ n) (v₀ : Fin n) :
    ∃ S : List (Fin n),
      (cycleGraph n).IsLGrundySeq S ∧
      S.length = n - 1 ∧
      v₀ ∉ S ∧
      ∀ i : Fin S.length,
        ((cycleGraph n).lGrundyFootprint S i ∩ ({v₀}ᶜ : Set (Fin n))).Nonempty := by
  have hn0 : NeZero n := ⟨by omega⟩
  let u₁ : Fin n := ⟨1, by omega⟩
  let S₀ : List (Fin n) := cycleBaseSeq n
  have hS₀ : (cycleGraph n).IsLGrundySeq S₀ :=
    ⟨cycleBaseSeq_nodup n, fun i ↦ let ⟨w, hw, _⟩ := cycleBaseSeq_footprint hn i; ⟨w, hw⟩⟩
  let e : cycleGraph n ≃g cycleGraph n := cycleGraphAddEquiv n (v₀ - u₁)
  have hu₁ : u₁ = (1 : Fin n) := Fin.ext (by simp [u₁, Nat.mod_eq_of_lt (by omega : 1 < n)])
  have heu : e u₁ = v₀ := by
    change (v₀ - u₁) + u₁ = v₀
    exact sub_add_cancel v₀ u₁
  refine ⟨S₀.map e, (e.isLGrundySeq_map_iff S₀).mpr hS₀, ?_, ?_, fun i ↦ ?_⟩
  · simpa [S₀] using cycleBaseSeq_length hn
  · intro hv₀
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hv₀
    have hxu : x = ⟨1, by omega⟩ := e.injective (hxe.trans heu.symm)
    exact one_notMem_cycleBaseSeq hn (hxu ▸ hx)
  · have hi : i.1 < S₀.length := by simpa using i.2
    obtain ⟨w, hw, hwne⟩ := cycleBaseSeq_footprint hn ⟨i.1, hi⟩
    rw [mem_lGrundyFootprint_iff] at hw
    obtain ⟨hw1, hw2⟩ := hw
    refine ⟨e w, (mem_lGrundyFootprint_iff (cycleGraph n) (S₀.map e) i (e w)).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_closedNeighborSet] at hw1 ⊢
      rw [Fin.getElem_fin, List.getElem_map]
      exact hw1.imp (fun h ↦ by simp [S₀, h]) fun h ↦ e.map_adj_iff.mpr h
    · intro j hj hm
      rw [mem_neighborSet, Fin.getElem_fin, List.getElem_map, e.map_adj_iff] at hm
      exact hw2 ⟨j.1, lt_trans hj hi⟩ hj hm
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      exact hwne (e.injective (heq.trans heu.symm))

/-- For every `n ≥ 3`, the L-Grundy domination number of the cycle `cycleGraph n` is `n - 1`. -/
theorem lGrundyDominationNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).lGrundyDominationNumber = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hle : (cycleGraph (m + 3)).lGrundyDominationNumber ≤ m + 3 - 1 := by
    simpa [Fintype.card_fin] using
      (lGrundyDominationNumber_le_card_sub_one_of_two_le_degree (G := cycleGraph (m + 3))
        fun _ ↦ by rw [cycleGraph_degree_three_le])
  obtain ⟨S, hS, hlen, _, _⟩ := exists_isLGrundySeq_cycleGraph_avoid hn (0 : Fin (m + 3))
  have hge : m + 3 - 1 ≤ (cycleGraph (m + 3)).lGrundyDominationNumber := by
    simpa [hlen] using hS.length_le_lGrundyDominationNumber
  exact le_antisymm hle hge

end Cycles

/-! ### 2. Cycles with a Single Pendant Leaf -/

section CycleWithLeaf

/-- Attach a single pendant leaf `Sum.inr ()` to a graph `G` at root vertex `r : V`. -/
@[expose] def attachSingleLeaf {V : Type*} (G : SimpleGraph V) (r : V) :
    SimpleGraph (V ⊕ Unit) where
  Adj x y := match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr _ => a = r
    | .inr _, .inl b => b = r
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | ⟨⟩) (b | ⟨⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | ⟨⟩) h
    · exact G.loopless.irrefl a h
    · exact h⟩

lemma attachSingleLeaf_def {V : Type*} (G : SimpleGraph V) (r : V) (x y : V ⊕ Unit) :
    (attachSingleLeaf G r).Adj x y = match x, y with
      | .inl a, .inl b => G.Adj a b
      | .inl a, .inr _ => a = r
      | .inr _, .inl b => b = r
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma attachSingleLeaf_adj_inl_inl {V : Type*} (G : SimpleGraph V)
    (r a b : V) : (attachSingleLeaf G r).Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl

@[simp, grind =] lemma attachSingleLeaf_adj_inl_inr {V : Type*} (G : SimpleGraph V)
    (r a : V) (u : Unit) : (attachSingleLeaf G r).Adj (.inl a) (.inr u) ↔ a = r := Iff.rfl

@[simp, grind =] lemma attachSingleLeaf_adj_inr_inl {V : Type*} (G : SimpleGraph V)
    (r : V) (u : Unit) (b : V) : (attachSingleLeaf G r).Adj (.inr u) (.inl b) ↔ b = r := Iff.rfl

@[grind =] lemma attachSingleLeaf_adj_inr_inr {V : Type*} (G : SimpleGraph V)
    (r : V) (u v : Unit) : (attachSingleLeaf G r).Adj (.inr u) (.inr v) ↔ False := Iff.rfl

instance instDecidableRelAttachSingleLeafAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) : DecidableRel (attachSingleLeaf G r).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (G.Adj a b))
  | .inl a, .inr _ => inferInstanceAs (Decidable (a = r))
  | .inr _, .inl b => inferInstanceAs (Decidable (b = r))
  | .inr _, .inr _ => Decidable.isFalse id

/-- The cycle graph `cycleGraph k` with a single pendant leaf attached at vertex `1 : Fin k`. -/
abbrev cycleWithLeaf (k : ℕ) [NeZero k] : SimpleGraph (Fin k ⊕ Unit) :=
  attachSingleLeaf (cycleGraph k) (1 : Fin k)

/-- Attaching a single pendant leaf to `cycleGraph k` (`3 ≤ k`) at any vertex `r : Fin k` yields
L-Grundy domination number `k + 1`. -/
theorem lGrundyDominationNumber_attachSingleLeaf_cycleGraph {k : ℕ} (hk : 3 ≤ k)
    (r : Fin k) : (attachSingleLeaf (cycleGraph k) r).lGrundyDominationNumber = k + 1 := by
  let G := attachSingleLeaf (cycleGraph k) r
  have hle : G.lGrundyDominationNumber ≤ k + 1 := by
    have hcard := G.lGrundyDominationNumber_le_card
    simpa [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using hcard
  obtain ⟨S, hS, hSlen, hrS, hFoot⟩ := exists_isLGrundySeq_cycleGraph_avoid hk r
  let T₀ : List (Fin k ⊕ Unit) := .inr () :: S.map .inl
  let T : List (Fin k ⊕ Unit) := T₀ ++ [.inl r]
  have hTlen : T.length = k + 1 := by
    simp only [T, T₀, List.length_append, List.length_cons, List.length_map, List.length_nil,
      hSlen]
    omega
  have hT₀ : G.IsLGrundySeq T₀ := by
    refine ⟨List.nodup_cons.mpr ⟨by simp, hS.nodup.map Sum.inl_injective⟩, fun i ↦ ?_⟩
    rcases i with ⟨_ | m, hi⟩
    · refine ⟨.inr (), (mem_lGrundyFootprint_iff G T₀ ⟨0, hi⟩ (.inr ())).mpr ⟨Or.inl rfl, ?_⟩⟩
      intro j hj
      have : j.1 < 0 := hj
      omega
    · have hm : m < S.length := by simpa [T₀] using hi
      obtain ⟨w, hw, hwr⟩ := hFoot ⟨m, hm⟩
      rw [mem_lGrundyFootprint_iff] at hw
      obtain ⟨hw1, hw2⟩ := hw
      have hwne : w ≠ r := by simpa using hwr
      have hget : T₀[m + 1]'hi = .inl S[m] := by simp [T₀]
      refine ⟨.inl w, (mem_lGrundyFootprint_iff G T₀ ⟨m + 1, hi⟩ (.inl w)).mpr ⟨?_, ?_⟩⟩
      · rw [mem_closedNeighborSet, Fin.getElem_fin, hget]
        rw [mem_closedNeighborSet] at hw1
        exact hw1.imp (fun h ↦ by simp [h]) fun h ↦ by simpa [G] using h
      · intro j hj hmem
        rcases j with ⟨_ | j', hj'⟩
        · have hjget : T₀[0] = .inr () := rfl
          rw [mem_neighborSet, Fin.getElem_fin, hjget] at hmem
          exact hwne (by simpa [G] using hmem)
        · have hj'm : j' < m := by have : j' + 1 < m + 1 := hj; omega
          have hjget : T₀[j' + 1]'hj' = .inl S[j'] := by simp [T₀]
          rw [mem_neighborSet, Fin.getElem_fin, hjget] at hmem
          exact hw2 ⟨j', lt_trans hj'm hm⟩ hj'm (by simpa [G, mem_neighborSet] using hmem)
  have hT : G.IsLGrundySeq T := by
    rw [isLGrundySeq_concat_iff]
    refine ⟨hT₀, ?_, .inr (), Or.inr (by simp [G]), fun hm ↦ ?_⟩
    · simp only [T₀, List.mem_cons, List.mem_map, reduceCtorEq, Sum.inl.injEq, false_or]
      rintro ⟨x, hx, rfl⟩
      exact hrS hx
    · rw [mem_setNeighborSet] at hm
      obtain ⟨u, hu, hadj⟩ := hm
      simp only [Set.mem_ofPred_eq, T₀, List.mem_cons, List.mem_map] at hu
      rcases hu with rfl | ⟨x, hx, rfl⟩
      · simp [G] at hadj
      · have hxr : x = r := by simpa [G] using hadj
        exact hrS (hxr ▸ hx)
  have hge : k + 1 ≤ G.lGrundyDominationNumber := by
    simpa [hTlen] using hT.length_le_lGrundyDominationNumber
  exact le_antisymm hle hge

/-- For `k ≥ 3`, `cycleWithLeaf k` has L-Grundy domination number `k + 1`. -/
theorem lGrundyDominationNumber_cycleWithLeaf {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    (cycleWithLeaf k).lGrundyDominationNumber = k + 1 :=
  lGrundyDominationNumber_attachSingleLeaf_cycleGraph hk 1

/-- Any finite graph obtained by attaching a degree-1 leaf `u` to a cycle graph `cycleGraph k`
(`3 ≤ k`) satisfies $\gamma_{\mathrm{gr}}^L(G) = |V(G)|$. -/
theorem lGrundyDominationNumber_eq_card_of_pendant_induce_iso_cycleGraph
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (hdeg : G.degree u = 1) {k : ℕ} (hk : 3 ≤ k)
    (e : G.induce ({u}ᶜ : Set V) ≃g cycleGraph k) :
    G.lGrundyDominationNumber = Fintype.card V := by
  classical
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hdeg
  have hur : G.Adj u r := (G.mem_neighborFinset u r).mp (hr ▸ Finset.mem_singleton_self r)
  have hru : r ∈ ({u}ᶜ : Set V) := G.ne_of_adj hur |>.symm
  have hadj_u : ∀ v : V, G.Adj u v ↔ v = r := fun v ↦ by
    rw [← G.mem_neighborFinset u v, hr, Finset.mem_singleton]
  let r₀ : Fin k := e ⟨r, hru⟩
  let toFun : V → Fin k ⊕ Unit := fun v ↦ if hv : v = u then .inr () else .inl (e ⟨v, hv⟩)
  let invFun : Fin k ⊕ Unit → V
    | .inl x => (e.symm x).1
    | .inr _ => u
  let iso : G ≃g attachSingleLeaf (cycleGraph k) r₀ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun v ↦ by
        by_cases hv : v = u
        · subst hv; simp [toFun, invFun]
        · simp [toFun, invFun, hv]
      right_inv := by
        rintro (a | ⟨⟩)
        · have hne : (e.symm a).1 ≠ u := (e.symm a).2
          have heq : (⟨(e.symm a).1, hne⟩ : ({u}ᶜ : Set V)) = e.symm a := Subtype.coe_eta _ _
          simp [toFun, invFun, hne, heq]
        · simp [toFun, invFun]
      map_rel_iff' := by
        intro v w
        change (attachSingleLeaf (cycleGraph k) r₀).Adj (toFun v) (toFun w) ↔ G.Adj v w
        have hto_eq : toFun u = .inr () := by simp [toFun]
        have hto_ne : ∀ {x} (hx : x ≠ u), toFun x = .inl (e ⟨x, hx⟩) :=
          fun hx ↦ by simp [toFun, hx]
        by_cases hv : v = u <;> by_cases hw : w = u
        · subst hv; subst hw; simp [hto_eq]
        · subst hv
          rw [hto_eq, hto_ne hw, attachSingleLeaf_adj_inr_inl, hadj_u w,
            e.injective.eq_iff, Subtype.ext_iff]
        · subst hw
          rw [hto_ne hv, hto_eq, attachSingleLeaf_adj_inl_inr, G.adj_comm, hadj_u v,
            e.injective.eq_iff, Subtype.ext_iff]
        · rw [hto_ne hv, hto_ne hw, attachSingleLeaf_adj_inl_inl, e.map_adj_iff]
          rfl }
  have hcard : Fintype.card V = k + 1 := by
    calc
      Fintype.card V = Fintype.card (Fin k ⊕ Unit) := Fintype.card_congr iso.toEquiv
      _ = k + 1 := by simp
  rw [iso.lGrundyDominationNumber_eq, lGrundyDominationNumber_attachSingleLeaf_cycleGraph hk r₀,
    hcard]

end CycleWithLeaf

end Papers.arxiv_2108_12264
