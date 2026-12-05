module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangjun Zhu, Yakun Zhao, Yijun Cui,
   "Freiman $t$-spread principal Borel ideals", arXiv:2107.05435,
   https://arxiv.org/abs/2107.05435. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Guangjun Zhu, Yakun Zhao, and Yijun Cui
- Title: "Freiman t-spread principal Borel ideals"
- Source: arXiv:2107.05435 (v1), https://arxiv.org/abs/2107.05435
- Copyright (c) 2021 Guangjun Zhu, Yakun Zhao, and Yijun Cui. Retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without warranties of any kind (CC BY 4.0, Section 5).
- Adaptation notice: AI-generated Lean 4 formalization adapted/modified from the source preprint.
- Non-endorsement notice: Adaptation does not imply endorsement by the original authors/licensor.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.RingTheory.SortableIdeal.PrincipalBorel
public import PaperLib.RingTheory.SortableIdeal.Sorting

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Obstructions, Clique-Chain Chordality, and Borel Sorted-Graph Transport

Establishes reusable graph-theoretic obstructions and chordality criteria used throughout the
classification of Freiman `t`-spread principal Borel ideals in Guangjun Zhu, Yakun Zhao, and
Yijun Cui, *"Freiman `t`-spread principal Borel ideals"* (`arXiv:2107.05435v1`):

1. **Induced `4`-cycle embeddings and universal-apex Ferrers-chain chordality**: constructs
   induced embeddings `cycleGraph 4 ↪g G` (`cycleGraphFourEmbedding`) and proves chordality of
   simple graphs covered by universal vertices together with two cliques joined by a monotone-degree
   Ferrers relation (`isChordal_of_universal_clique_chain`).
2. **Tuple-interleaving criterion and sorted-graph transport**: characterizes
   `Finsupp.IsSortedExpPair` on `Finsupp.tupleToExp` (`isSortedExpPair_tupleToExp_iff`) and builds
   the canonical graph isomorphism `tSpreadBorelSortedGraphIso` between
   `MvPolynomial.sortedGraph (tSpreadBorel t (tupleMonomial R idx))` and
   `Finsupp.sortedExpGraph (Fin.tSpreadBorelFinset t idx)`.

## Main declarations

- `Papers.arxiv_2107_05435.cycleGraphFourEmbedding`,
  `Papers.arxiv_2107_05435.not_isChordal_of_cycleFour`,
  `Papers.arxiv_2107_05435.isChordal_of_universal_clique_chain`,
  `Papers.arxiv_2107_05435.eq_top_of_graphIso_top`: induced `4`-cycle embeddings, chordality
  from universal vertices and Ferrers clique chains, and graph-isomorphism transfer of completeness.
- `Papers.arxiv_2107_05435.isSortedExpPair_tupleToExp_iff`,
  `Papers.arxiv_2107_05435.tSpreadBorelSortedGraphIso`,
  `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_iff`,
  `Papers.arxiv_2107_05435.liftBorelCycleFour`: tuple interleaving and Borel sorted-graph
  transport.

## Source correspondence

Cites `main.tex` (`arXiv:2107.05435v1`, Section 2):

- Graph-theoretic tools supporting `` (Theorem 2.2), ``
  (Theorem 2.4), and `` (Theorem 2.5).

## Formalization Notes

None in these foundational graph tools; see `README.md#formalization-notes` for the degree-`2`
statement erratum in the Introduction summary.
-/

@[expose] public section

namespace Papers.arxiv_2107_05435

open Finsupp MvPolynomial SimpleGraph

/-! ### 1. Induced `4`-cycle embeddings and universal-clique-chain chordality -/

section CycleFourAndChain
variable {V : Type*} {G : SimpleGraph V}

private lemma cycleGraph_adj_iff_of_three_le {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (cycleGraph m).Adj i j ↔ j = i + ⟨1, by omega⟩ ∨ i = j + ⟨1, by omega⟩ := by
  have hm0 : NeZero m := ⟨by omega⟩
  have h1 : (⟨1, by omega⟩ : Fin m) = (1 : Fin m) := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  rw [h1]
  exact ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦
    h.elim (fun hj ↦ hj ▸ TauCeti.cycleGraph_adj_add_one hm i)
      (fun hi ↦ (hi ▸ TauCeti.cycleGraph_adj_add_one hm j).symm)⟩

/-- Induced graph embedding `cycleGraph 4 ↪g G` from four vertices `v₀, v₁, v₂, v₃` forming a
`4`-cycle `v₀ — v₁ — v₂ — v₃ — v₀` with non-adjacent diagonals `v₀ ≠ v₂` and `v₁ ≠ v₃`. -/
def cycleGraphFourEmbedding {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (hne02 : v₀ ≠ v₂) (hn02 : ¬ G.Adj v₀ v₂) (hne13 : v₁ ≠ v₃) (hn13 : ¬ G.Adj v₁ v₃) :
    cycleGraph 4 ↪g G where
  toFun := ![v₀, v₁, v₂, v₃]
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
    all_goals first | exact False.elim (h01.ne hij) | exact False.elim (h01.ne' hij) |
      exact False.elim (h12.ne hij) | exact False.elim (h12.ne' hij) |
      exact False.elim (h23.ne hij) | exact False.elim (h23.ne' hij) |
      exact False.elim (h30.ne hij) | exact False.elim (h30.ne' hij) |
      exact False.elim (hne02 hij) | exact False.elim (hne02 hij.symm) |
      exact False.elim (hne13 hij) | exact False.elim (hne13 hij.symm)
  map_rel_iff' {i j} := by
    rw [cycleGraph_adj_iff_of_three_le (by omega)]
    fin_cases i <;> fin_cases j <;> dsimp
    all_goals first
      | exact ⟨fun h ↦ False.elim (G.loopless.irrefl _ h), by simp⟩
      | exact ⟨fun _ ↦ by simp, fun _ ↦ h01⟩ | exact ⟨fun _ ↦ by simp, fun _ ↦ h01.symm⟩
      | exact ⟨fun _ ↦ by simp, fun _ ↦ h12⟩ | exact ⟨fun _ ↦ by simp, fun _ ↦ h12.symm⟩
      | exact ⟨fun _ ↦ by simp, fun _ ↦ h23⟩ | exact ⟨fun _ ↦ by simp, fun _ ↦ h23.symm⟩
      | exact ⟨fun _ ↦ by simp, fun _ ↦ h30⟩ | exact ⟨fun _ ↦ by simp, fun _ ↦ h30.symm⟩
      | exact ⟨fun h ↦ False.elim (hn02 h), by simp⟩
      | exact ⟨fun h ↦ False.elim (hn02 h.symm), by simp⟩
      | exact ⟨fun h ↦ False.elim (hn13 h), by simp⟩
      | exact ⟨fun h ↦ False.elim (hn13 h.symm), by simp⟩

/-- Definitional characterization of `cycleGraphFourEmbedding`. -/
lemma cycleGraphFourEmbedding_def {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (hne02 : v₀ ≠ v₂) (hn02 : ¬ G.Adj v₀ v₂) (hne13 : v₁ ≠ v₃) (hn13 : ¬ G.Adj v₁ v₃) :
    (cycleGraphFourEmbedding h01 h12 h23 h30 hne02 hn02 hne13 hn13 : Fin 4 → V) =
      ![v₀, v₁, v₂, v₃] := rfl

@[simp, grind =] lemma cycleGraphFourEmbedding_apply {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (hne02 : v₀ ≠ v₂) (hn02 : ¬ G.Adj v₀ v₂) (hne13 : v₁ ≠ v₃) (hn13 : ¬ G.Adj v₁ v₃)
    (i : Fin 4) :
    cycleGraphFourEmbedding h01 h12 h23 h30 hne02 hn02 hne13 hn13 i = ![v₀, v₁, v₂, v₃] i := rfl

/-- Any simple graph admitting four vertices with induced `4`-cycle adjacencies is not chordal. -/
theorem not_isChordal_of_cycleFour {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (hne02 : v₀ ≠ v₂) (hn02 : ¬ G.Adj v₀ v₂) (hne13 : v₁ ≠ v₃) (hn13 : ¬ G.Adj v₁ v₃) :
    ¬ G.IsChordal := fun hch ↦
  (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch 4 le_rfl).false
    (cycleGraphFourEmbedding h01 h12 h23 h30 hne02 hn02 hne13 hn13)

private lemma val_add_one_fin {m : ℕ} (hm : 2 ≤ m) (x : Fin m) :
    (x + ⟨1, by omega⟩).val = (x.val + 1) % m := Fin.val_add _ _

private lemma add_k_mod_ne_self {m k : ℕ} (hm : 4 ≤ m) (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    {a : ℕ} (ha : a < m) : (a + k) % m ≠ a := by
  rcases lt_or_ge (a + k) m with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega

private lemma not_cycleGraph_adj_shift_two {m : ℕ} (hm : 4 ≤ m) (i : Fin m) :
    let j : Fin m := ⟨(i.val + 2) % m, Nat.mod_lt _ (by omega)⟩
    i ≠ j ∧ ¬ (cycleGraph m).Adj i j := by
  intro j; refine ⟨fun h ↦ add_k_mod_ne_self hm (by omega) (by omega) i.isLt
    (congrArg Fin.val h).symm, fun hadj ↦ ?_⟩
  rcases (cycleGraph_adj_iff_of_three_le (by omega) i j).mp hadj with hj | hi
  · have hv := congrArg Fin.val hj; rw [val_add_one_fin (by omega)] at hv
    rcases lt_or_ge (i.val + 2) m with hlt2 | hge2 <;>
      rcases lt_or_ge (i.val + 1) m with hlt1 | hge1
    · dsimp [j] at hv; rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1] at hv; omega
    · omega
    · dsimp [j] at hv
      rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt1] at hv; omega
    · dsimp [j] at hv; rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have hv := congrArg Fin.val hi; rw [val_add_one_fin (by omega)] at hv; dsimp [j] at hv
    rw [Nat.mod_add_mod] at hv
    exact add_k_mod_ne_self hm (k := 3) (by omega) (by omega) i.isLt hv.symm

private lemma not_triangle_cycleGraph {m : ℕ} (hm : 4 ≤ m) {i j k : Fin m}
    (hij : (cycleGraph m).Adj i j) (hjk : (cycleGraph m).Adj j k)
    (hik : (cycleGraph m).Adj i k) : False := by
  rcases (cycleGraph_adj_iff_of_three_le (by omega) i j).mp hij with hj | hi <;>
    rcases (cycleGraph_adj_iff_of_three_le (by omega) i k).mp hik with hk | hi'
  · exact hjk.ne (hj.trans hk.symm)
  · rw [hj, hi'] at hjk; rcases (cycleGraph_adj_iff_of_three_le (by omega) _ k).mp hjk with h1 | h2
    · have hv := congrArg Fin.val h1; rw [val_add_one_fin (by omega), val_add_one_fin (by omega),
        val_add_one_fin (by omega), Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod] at hv
      exact add_k_mod_ne_self hm (k := 3) (by omega) (by omega) k.isLt
        (by simpa [Nat.add_assoc] using hv.symm)
    · have hv := congrArg Fin.val (add_right_cancel h2); rw [val_add_one_fin (by omega)] at hv
      exact add_k_mod_ne_self hm (k := 1) (by omega) (by omega) k.isLt hv
  · subst hi; subst hk; rcases (cycleGraph_adj_iff_of_three_le (by omega) j _).mp hjk with h1 | h2
    · have hv := congrArg Fin.val (add_right_cancel h1.symm); rw [val_add_one_fin (by omega)] at hv
      exact add_k_mod_ne_self hm (k := 1) (by omega) (by omega) j.isLt hv.symm
    · have hv := congrArg Fin.val h2; rw [val_add_one_fin (by omega), val_add_one_fin (by omega),
        val_add_one_fin (by omega), Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod] at hv
      exact add_k_mod_ne_self hm (k := 3) (by omega) (by omega) j.isLt
        (by simpa [Nat.add_assoc] using hv.symm)
  · exact hjk.ne (add_right_cancel (hi.symm.trans hi'))

private lemma exists_three_of_three_le_card {α : Type*} {s : Finset α}
    (hs : 3 ≤ s.card) : ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hs' : 1 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hs'
  exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, c, Finset.mem_of_mem_erase hc,
    (Finset.ne_of_mem_erase hb).symm, hbc, (Finset.ne_of_mem_erase hc).symm⟩

/-- **Chordality of universal-apex Ferrers-bridged two-clique graphs.** Suppose `V` is covered by
sets `U`, `A`, and `B` such that every vertex in `U` is adjacent to all other vertices of `V`,
`A` and `B` are cliques in `G`, and cross-adjacencies between distinct `a ∈ A` and `b ∈ B` are
governed by `G.Adj a b ↔ gB b ≤ fA a` for functions `fA, gB : V → ℕ`. Then `G` is chordal. -/
theorem isChordal_of_universal_clique_chain {U A B : Set V} {fA gB : V → ℕ}
    (hcov : ∀ v : V, v ∈ U ∨ v ∈ A ∨ v ∈ B)
    (hU : ∀ u ∈ U, ∀ w : V, u ≠ w → G.Adj u w)
    (hA : G.IsClique A) (hB : G.IsClique B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → (G.Adj a b ↔ gB b ≤ fA a)) :
    G.IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun emb ↦ ?_⟩
  have hAB_mem : ∀ i : Fin m, emb i ∈ A ∨ emb i ∈ B := fun i ↦ by
    rcases hcov (emb i) with hiU | hiAB
    · obtain ⟨hne, hnadj⟩ := not_cycleGraph_adj_shift_two hm i
      exact False.elim (hnadj (emb.map_adj_iff.mp (hU (emb i) hiU _ (emb.injective.ne hne))))
    · exact hiAB
  rcases lt_or_eq_of_le hm with hm5 | rfl
  · classical
    let SA : Finset (Fin 5) := Finset.univ.filter fun r : Fin 5 ↦ emb ⟨r.val, by omega⟩ ∈ A
    let SB : Finset (Fin 5) := Finset.univ.filter fun r : Fin 5 ↦ emb ⟨r.val, by omega⟩ ∉ A
    have hcard : SA.card + SB.card = 5 := by
      simpa [SA, SB] using
        Finset.card_filter_add_card_filter_not (fun r : Fin 5 ↦ emb ⟨r.val, by omega⟩ ∈ A)
          (s := Finset.univ)
    have neFin : ∀ {x y : Fin 5}, x ≠ y → (⟨x.val, by omega⟩ : Fin m) ≠ ⟨y.val, by omega⟩ :=
      fun hxy heq ↦ hxy (Fin.ext (by simpa using congrArg Fin.val heq))
    rcases (by omega : 3 ≤ SA.card ∨ 3 ≤ SB.card) with h3A | h3B
    · obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := exists_three_of_three_le_card h3A
      exact not_triangle_cycleGraph hm
        (emb.map_adj_iff.mp (hA (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
          (emb.injective.ne (neFin hab))))
        (emb.map_adj_iff.mp (hA (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
          (emb.injective.ne (neFin hbc))))
        (emb.map_adj_iff.mp (hA (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2
          (emb.injective.ne (neFin hac))))
    · obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := exists_three_of_three_le_card h3B
      have toB : ∀ r : Fin 5, r ∈ SB → emb ⟨r.val, by omega⟩ ∈ B := fun r hr ↦
        (hAB_mem ⟨r.val, by omega⟩).resolve_left (Finset.mem_filter.mp hr).2
      exact not_triangle_cycleGraph hm
        (emb.map_adj_iff.mp (hB (toB a ha) (toB b hb) (emb.injective.ne (neFin hab))))
        (emb.map_adj_iff.mp (hB (toB b hb) (toB c hc) (emb.injective.ne (neFin hbc))))
        (emb.map_adj_iff.mp (hB (toB a ha) (toB c hc) (emb.injective.ne (neFin hac))))
  · have hadj {i j : Fin 4} (h : j = i + ⟨1, by omega⟩ ∨ i = j + ⟨1, by omega⟩) :
        G.Adj (emb i) (emb j) :=
      emb.map_adj_iff.mpr ((cycleGraph_adj_iff_of_three_le (by omega) i j).mpr h)
    have hadj01 := hadj (i := 0) (j := 1) (by decide)
    have hadj12 := hadj (i := 1) (j := 2) (by decide)
    have hadj23 := hadj (i := 2) (j := 3) (by decide)
    have hadj30 := hadj (i := 3) (j := 0) (by decide)
    have hnadj02 : ¬ G.Adj (emb 0) (emb 2) := fun h ↦
      absurd ((cycleGraph_adj_iff_of_three_le (by omega) 0 2).mp (emb.map_adj_iff.mp h)) (by decide)
    have hnadj13 : ¬ G.Adj (emb 1) (emb 3) := fun h ↦
      absurd ((cycleGraph_adj_iff_of_three_le (by omega) 1 3).mp (emb.map_adj_iff.mp h)) (by decide)
    have hne02 : emb 0 ≠ emb 2 := emb.injective.ne (by decide)
    have hne13 : emb 1 ≠ emb 3 := emb.injective.ne (by decide)
    have splitAB {i j : Fin 4} (hne : emb i ≠ emb j) (hnadj : ¬ G.Adj (emb i) (emb j)) :
        (emb i ∈ A ∧ emb j ∈ B) ∨ (emb i ∈ B ∧ emb j ∈ A) := by
      rcases hAB_mem i with hiA | hiB <;> rcases hAB_mem j with hjA | hjB
      · exact False.elim (hnadj (hA hiA hjA hne))
      · exact Or.inl ⟨hiA, hjB⟩
      · exact Or.inr ⟨hiB, hjA⟩
      · exact False.elim (hnadj (hB hiB hjB hne))
    have step {a b : V} (ha : a ∈ A) (hb : b ∈ B) (h : G.Adj a b) : gB b ≤ fA a :=
      (hAB a ha b hb h.ne).mp h
    have nstep {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hne : a ≠ b) (hn : ¬ G.Adj a b) :
        fA a < gB b := not_le.mp (mt (hAB a ha b hb hne).mpr hn)
    rcases splitAB hne02 hnadj02 with ⟨h0A, h2B⟩ | ⟨h0B, h2A⟩ <;>
      rcases splitAB hne13 hnadj13 with ⟨h1A, h3B⟩ | ⟨h1B, h3A⟩
    · have := nstep h0A h2B hne02 hnadj02; have := step h1A h2B hadj12
      have := nstep h1A h3B hne13 hnadj13; have := step h0A h3B hadj30.symm; omega
    · have := nstep h0A h2B hne02 hnadj02; have := step h3A h2B hadj23.symm
      have := nstep h3A h1B hne13.symm (mt Adj.symm hnadj13); have := step h0A h1B hadj01; omega
    · have := nstep h2A h0B hne02.symm (mt Adj.symm hnadj02); have := step h1A h0B hadj01.symm
      have := nstep h1A h3B hne13 hnadj13; have := step h2A h3B hadj23; omega
    · have := nstep h2A h0B hne02.symm (mt Adj.symm hnadj02); have := step h3A h0B hadj30
      have := nstep h3A h1B hne13.symm (mt Adj.symm hnadj13)
      have := step h2A h1B hadj12.symm; omega

/-- If `G ≃g H` and `H = ⊤`, then `G = ⊤`. -/
lemma eq_top_of_graphIso_top {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (hH : H = ⊤) :
    G = ⊤ := by ext u v; simp [← e.map_adj_iff, hH, e.injective.ne_iff]

end CycleFourAndChain

/-! ### 2. Tuple-interleaving criterion and sorted-graph transport -/

section Transport
variable {d n t : ℕ}

/-- Monotone-tuple interleaving characterization of `Finsupp.IsSortedExpPair` on
`Finsupp.tupleToExp`. -/
theorem isSortedExpPair_tupleToExp_iff {u v : Fin d → Fin n}
    (hu : Monotone u) (hv : Monotone v) :
    IsSortedExpPair (tupleToExp u) (tupleToExp v) ↔
      ((∀ j : Fin d, u j ≤ v j) ∧ (∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → v j₁ ≤ u j₂)) ∨
      ((∀ j : Fin d, v j ≤ u j) ∧ (∀ j₁ j₂ : Fin d, j₁.val + 1 = j₂.val → u j₁ ≤ v j₂)) :=
  isSortedExpPair_iff_interleaving hu hv (tupleToExp_def u) (tupleToExp_def v)

/-- Canonical graph isomorphism between `sortedGraph (tSpreadBorel t (tupleMonomial R idx))` and
`Finsupp.sortedExpGraph (Fin.tSpreadBorelFinset t idx)` over a nontrivial commutative semiring `R`.
-/
noncomputable def tSpreadBorelSortedGraphIso (R : Type*) [CommSemiring R] [Nontrivial R]
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    sortedGraph (tSpreadBorel t (tupleMonomial R idx)) ≃g
      sortedExpGraph (Fin.tSpreadBorelFinset t idx) where
  toFun u := ⟨u.1, (minimalMonomialFinset_tSpreadBorel_tupleMonomial (R := R) hidx) ▸ u.2⟩
  invFun v := ⟨v.1, (minimalMonomialFinset_tSpreadBorel_tupleMonomial (R := R) hidx).symm ▸ v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, sortedExpGraph_adj, sortedGraph_adj, ne_eq, Subtype.ext_iff]

/-- Definitional characterization of `tSpreadBorelSortedGraphIso`. -/
lemma tSpreadBorelSortedGraphIso_def (R : Type*) [CommSemiring R] [Nontrivial R]
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (u : ↥(minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)))) :
    (tSpreadBorelSortedGraphIso R hidx u).1 = u.1 := rfl

@[simp, grind =] lemma coe_tSpreadBorelSortedGraphIso (R : Type*) [CommSemiring R] [Nontrivial R]
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (u : ↥(minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)))) :
    (tSpreadBorelSortedGraphIso R hidx u : Fin n →₀ ℕ) = u.1 := rfl

@[simp, grind =] lemma coe_tSpreadBorelSortedGraphIso_symm (R : Type*) [CommSemiring R]
    [Nontrivial R] {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (v : ↥(Fin.tSpreadBorelFinset t idx)) :
    ((tSpreadBorelSortedGraphIso R hidx).symm v : Fin n →₀ ℕ) = v.1 := rfl

/-- Over a nontrivial commutative semiring `R`,
`sortedGraph (tSpreadBorel t (tupleMonomial R idx))` is chordal if and only if
`Finsupp.sortedExpGraph (Fin.tSpreadBorelFinset t idx)` is chordal. -/
@[grind =] theorem isChordal_sortedGraph_tSpreadBorel_iff (R : Type*) [CommSemiring R]
    [Nontrivial R] {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    (sortedGraph (tSpreadBorel t (tupleMonomial R idx))).IsChordal ↔
      (sortedExpGraph (Fin.tSpreadBorelFinset t idx)).IsChordal :=
  (tSpreadBorelSortedGraphIso R hidx).isChordal_iff

/-- Transports a `cycleGraph 4` embedding on `sortedExpGraph (Fin.tSpreadBorelFinset t idx)` across
`tSpreadBorelSortedGraphIso` to `sortedGraph (tSpreadBorel t (tupleMonomial R idx))`. -/
noncomputable def liftBorelCycleFour {R : Type*} [CommSemiring R] [Nontrivial R]
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    (emb : cycleGraph 4 ↪g sortedExpGraph (Fin.tSpreadBorelFinset t idx)) :
    cycleGraph 4 ↪g sortedGraph (tSpreadBorel t (tupleMonomial R idx)) :=
  (tSpreadBorelSortedGraphIso R hidx).symm.toEmbedding.comp emb

end Transport

end Papers.arxiv_2107_05435
