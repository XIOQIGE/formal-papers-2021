module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.Defs
public import Papers.arxiv_2105_12093.PartitionTreeDefs
public import Papers.arxiv_2105_12093.TreeStructure
public import Papers.arxiv_2105_12093.TreeVPT
public import Papers.arxiv_2105_12093.CaterpillarDecomp
public import CslibFrontier.Algorithms.Lean.OptimalBST.Basic
public import CslibFrontier.Algorithms.WordRAM.OptimalBST
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# `O(n³)` Word-RAM Dynamic Programming Algorithms for Caterpillars

This module formalizes Theorem `thm:caterpillar` (`main.tex:555-569`) and its `VPT-sum` analogue
(`main.tex:594`) of `arXiv:2105.12093` under standard Lean axioms, reducing both caterpillar
interval dynamic programs to `Cslib.Algorithms.WordRAM.OptimalBST.plainBSTProgram`
(`≤ 17 * (n + 1)³` Word-RAM instructions at every fitting word width).

## Main definitions

* `caterpillarDCInstance`: executable `OptimalBSTInstance` encoding the `DC-value` interval DP
  for a caterpillar given its spine star sizes `s : List ℕ`.
* `caterpillarVPTInstance`: executable `OptimalBSTInstance` encoding the `VPT-sum` interval DP
  for a caterpillar given its spine star sizes `s : List ℕ`.

## Main results

* `exists_caterpillar_starSizeList`: every finite caterpillar admits a star-size list `s` whose
  `caterpillarDCInstance` and `caterpillarVPTInstance` compute `dcValue G` and `vptSum G` exactly.
* `dcValue_caterpillar_wordRAM_cubic`: Theorem (`thm:caterpillar`, `main.tex:555-569`),
  `plainBSTProgram` computes `dcValue G` of any finite caterpillar `G` in at most
  `17 * (|V| + 1)³` Word-RAM instructions at every fitting word width.
* `vptSum_caterpillar_wordRAM_cubic`: companion `O(n³)` Word-RAM algorithm for `vptSum G` of any
  finite caterpillar `G` (`main.tex:594`).
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph
open Cslib.Algorithms.Lean.OptimalBST
open Cslib.Algorithms.WordRAM.OptimalBST
open Cslib.WordRAM

universe u

/-! ### Helper Lemmas -/

private lemma card_coe_set_finset' {V : Type u} (S : Finset V) :
    Fintype.card (S : Set V) = S.card := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe), Fintype.card_coe]

private lemma inf'_add_right' {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) (c : ℕ) :
    s.inf' hs f + c = s.inf' hs (fun x => f x + c) := by
  apply le_antisymm
  · refine Finset.le_inf' hs _ fun x hx => Nat.add_le_add_right (Finset.inf'_le f hx) c
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hmin]
    exact Finset.inf'_le (fun y => f y + c) hx

private lemma list_sum_eq_sum_range_getD (l : List ℕ) :
    l.sum = ∑ m ∈ Finset.range l.length, l.getD m 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, List.getD_cons_zero]
    simp [Nat.add_comm]

/-- Congruence for `optCost` when two weight functions agree on all subintervals of `[i, j]`. -/
private theorem optCost_congr_interval {w₁ w₂ : ℕ → ℕ → ℕ} {i j : ℕ}
    (h : ∀ a b, i ≤ a → a < b → b ≤ j → w₁ a b = w₂ a b) :
    optCost w₁ i j = optCost w₂ i j := by
  suffices ∀ (d a b : ℕ), b - a ≤ d → i ≤ a → b ≤ j → optCost w₁ a b = optCost w₂ a b from
    this (j - i) i j le_rfl le_rfl le_rfl
  intro d
  induction d with
  | zero =>
    intro a b hba _ _
    rw [optCost_of_le w₁ (by omega), optCost_of_le w₂ (by omega)]
  | succ m ih =>
    intro a b hba ha hb
    by_cases hab : a < b
    · rw [optCost_eq w₁ hab, optCost_eq w₂ hab, h a b ha hab hb]
      congr 1
      refine Finset.inf'_congr _ rfl fun k hk => ?_
      rcases Finset.mem_Ioc.mp hk with ⟨hak, hkb⟩
      rw [splitCost, splitCost,
        ih a (k - 1) (by omega) ha (by omega),
        ih k b (by omega) (by omega) hb]
    · rw [optCost_of_le w₁ (by omega), optCost_of_le w₂ (by omega)]

/-- Adding a constant `c` only at the top cell `(0, n)` (`0 < n`) shifts `optCost w 0 n` by `c`. -/
private theorem optCost_top_add (w : ℕ → ℕ → ℕ) {n : ℕ} (hn : 0 < n) (c : ℕ) :
    optCost (fun a b => (if a = 0 ∧ b = n then c else 0) + w a b) 0 n = c + optCost w 0 n := by
  let w' : ℕ → ℕ → ℕ := fun a b => (if a = 0 ∧ b = n then c else 0) + w a b
  rw [optCost_eq w' hn, optCost_eq w hn]
  have htop : w' 0 n = c + w 0 n := by simp [w']
  rw [htop, Nat.add_assoc]
  congr 1
  congr 1
  refine Finset.inf'_congr _ rfl fun k hk => ?_
  rcases Finset.mem_Ioc.mp hk with ⟨hk0, hkn⟩
  rw [splitCost, splitCost]
  have hL : optCost w' 0 (k - 1) = optCost w 0 (k - 1) :=
    optCost_congr_interval fun a b _ _ hb => by
      have : b ≠ n := by omega
      simp [w', this]
  have hR : optCost w' k n = optCost w k n :=
    optCost_congr_interval fun a b ha _ _ => by
      have : a ≠ 0 := by omega
      simp [w', this]
  rw [hL, hR]

/-! ### Executable Optimal-BST Reductions and `O(n³)` Word-RAM Theorems (`thm:caterpillar`) -/

/-- Executable `OptimalBSTInstance` encoding the `DC-value` DP for a caterpillar given its list of
spine star sizes `s : List ℕ` (with `s.length ≥ 1` and every entry `≥ 1`). -/
@[expose] def caterpillarDCInstance (s : List ℕ) : OptimalBSTInstance :=
  if s.length ≤ 1 then
    let n := s.getD 0 0
    OptimalBSTInstance.ofWeight 1 (fun _ _ => n * (n + 1) / 2 - 1)
  else
    let p := s.length
    let baseSum := ∑ m ∈ Finset.range p, (s.getD m 0 * (s.getD m 0 + 1) / 2 - 1)
    OptimalBSTInstance.ofWeight (p - 1) (fun a b =>
      (if a = 0 ∧ b = p - 1 then baseSum else 0) + ∑ m ∈ Finset.Icc a b, s.getD m 0)

/-- Executable `OptimalBSTInstance` encoding the `VPT-sum` DP for a caterpillar given its list of
spine star sizes `s : List ℕ` (with `s.length ≥ 1` and every entry `≥ 1`). -/
@[expose] def caterpillarVPTInstance (s : List ℕ) : OptimalBSTInstance :=
  let p := s.length
  let leafSum := ∑ m ∈ Finset.range p, (s.getD m 0 - 1)
  OptimalBSTInstance.ofWeight p (fun a b =>
    (if a = 0 ∧ b = p then leafSum else 0) + ∑ m ∈ Finset.Ico a b, s.getD m 0)

private lemma optCost_caterpillarDCInstance_eq {V : Type u} [Fintype V] {G : SimpleGraph V}
    {p : ℕ} (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    (φ : spineTree G ≃g pathGraph p) (hp : 0 < p) :
    (plainBST (caterpillarDCInstance (starSizeList G φ)).weightFn
      (caterpillarDCInstance (starSizeList G φ)).numKeys).cost = dcValue G := by
  classical
  set s := starSizeList G φ
  have hslen : s.length = p := starSizeList_length φ
  rw [plainBST_eq]
  unfold caterpillarDCInstance
  by_cases hp1 : s.length ≤ 1
  · simp only [hp1, ↓reduceIte, OptimalBSTInstance.ofWeight_numKeys,
      OptimalBSTInstance.optCost_ofWeight_eq]
    have hp_eq1 : p = 1 := by omega
    subst hp_eq1
    have hG_star : IsStar G := by
      have huniv : subCat G φ 0 0 = Finset.univ := subCat_eq_univ hTree hcard φ Nat.zero_lt_one
      have hst := starCluster_isStar hTree hcard φ ⟨0, Nat.zero_lt_one⟩
      rw [← subCat_diag φ ⟨0, Nat.zero_lt_one⟩, huniv] at hst
      rcases isStar_iff.mp hst with ⟨c, hc⟩
      refine isStar_iff.mpr ⟨c.1, ?_⟩
      ext u v
      have heq := iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hc)
        ⟨u, Finset.mem_univ u⟩) ⟨v, Finset.mem_univ v⟩)
      change G.Adj u v ↔
        (SimpleGraph.starGraph c).Adj ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ at heq
      rw [heq, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj]
      simp [Subtype.ext_iff]
    have hs0 : s.getD 0 0 = Fintype.card V := by
      have hcard0 := subCat_card hTree hcard φ (a := 0) (b := 0) Nat.zero_lt_one
      rw [subCat_eq_univ hTree hcard φ Nat.zero_lt_one, Finset.card_univ, Finset.Icc_self,
        Finset.sum_singleton] at hcard0
      exact hcard0.symm
    rw [optCost_eq _ Nat.zero_lt_one, dcValue_of_isStar hG_star, hs0]
    have hIoc1 : Finset.Ioc 0 1 = {1} := by ext x; simp
    have hinf : (Finset.Ioc 0 1).inf' (Finset.nonempty_Ioc.mpr Nat.zero_lt_one)
        (splitCost (fun _ _ => Fintype.card V * (Fintype.card V + 1) / 2 - 1) 0 1) = 0 := by
      rw [Finset.inf'_congr _ hIoc1 (fun _ _ => rfl), Finset.inf'_singleton, splitCost,
        Nat.sub_self, optCost_of_le _ le_rfl, optCost_of_le _ le_rfl]
      rfl
    rw [hinf, add_zero]
  · simp only [hp1, ↓reduceIte, OptimalBSTInstance.ofWeight_numKeys,
      OptimalBSTInstance.optCost_ofWeight_eq]
    rw [hslen]
    let w : ℕ → ℕ → ℕ := fun a b => ∑ m ∈ Finset.Icc a b, s.getD m 0
    let base : ℕ → ℕ := fun m => s.getD m 0 * (s.getD m 0 + 1) / 2 - 1
    rw [optCost_top_add w (by omega : 0 < p - 1) (∑ m ∈ Finset.range p, base m)]
    have hshift : ∀ (d a b : ℕ), b - a ≤ d → a ≤ b → b < p →
        dcValue (G.induce (subCat G φ a b : Set V)) =
          optCost w a b + ∑ m ∈ Finset.Icc a b, base m := by
      intro d
      induction d with
      | zero =>
        intro a b hba hab hb
        have heq : a = b := by omega
        subst heq
        rw [optCost_of_le w le_rfl, zero_add, Finset.Icc_self, Finset.sum_singleton,
          subCat_diag φ ⟨a, hb⟩, dcValue_of_isStar (starCluster_isStar hTree hcard φ ⟨a, hb⟩),
          card_coe_set_finset']
        dsimp only [base, s]
        rw [starSizeList_getD φ hb]
      | succ m ih =>
        intro a b hba hab hb
        by_cases hlt : a < b
        · rw [dcValue_caterpillar_recurrence hTree hcard φ hlt hb, optCost_eq w hlt]
          have hIcc_split : ∀ k ∈ Finset.Ico a b,
              ∑ t ∈ Finset.Icc a b, base t =
                (∑ t ∈ Finset.Icc a k, base t) + (∑ t ∈ Finset.Icc (k + 1) b, base t) := by
            intro k hk
            rcases Finset.mem_Ico.mp hk with ⟨hak, hkb⟩
            rw [← Finset.sum_union (by
              rw [Finset.disjoint_left]; intro t h1 h2
              have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
            congr 1; ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hrew_inf : (Finset.Ico a b).inf' (Finset.nonempty_Ico.mpr hlt) (fun k =>
                dcValue (G.induce (subCat G φ a k : Set V)) +
                  dcValue (G.induce (subCat G φ (k + 1) b : Set V))) =
              (Finset.Ioc a b).inf' (Finset.nonempty_Ioc.mpr hlt) (splitCost w a b) +
                ∑ t ∈ Finset.Icc a b, base t := by
            apply le_antisymm
            · rw [inf'_add_right']
              refine Finset.le_inf' _ _ fun k' hk' => ?_
              rcases Finset.mem_Ioc.mp hk' with ⟨hak', hk'b⟩
              have hk_mem : k' - 1 ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              refine (Finset.inf'_le _ hk_mem).trans_eq ?_
              rw [show k' - 1 + 1 = k' by omega,
                ih a (k' - 1) (by omega) (by omega) (by omega),
                ih k' b (by omega) hk'b hb,
                splitCost, hIcc_split (k' - 1) hk_mem,
                show k' - 1 + 1 = k' by omega]
              omega
            · rw [inf'_add_right']
              refine Finset.le_inf' _ _ fun k hk => ?_
              rcases Finset.mem_Ico.mp hk with ⟨hak, hkb⟩
              have hk'_mem : k + 1 ∈ Finset.Ioc a b := Finset.mem_Ioc.mpr ⟨by omega, hkb⟩
              refine (Finset.inf'_le _ hk'_mem).trans_eq ?_
              rw [ih a k (by omega) hak (by omega),
                ih (k + 1) b (by omega) hkb hb, splitCost, Nat.add_sub_cancel,
                hIcc_split k hk]
              omega
          rw [hrew_inf]
          change w a b + _ = _
          omega
        · have heq : a = b := by omega
          subst heq
          rw [optCost_of_le w le_rfl, zero_add, Finset.Icc_self, Finset.sum_singleton,
            subCat_diag φ ⟨a, hb⟩, dcValue_of_isStar (starCluster_isStar hTree hcard φ ⟨a, hb⟩),
            card_coe_set_finset']
          dsimp only [base, s]
          rw [starSizeList_getD φ hb]
    have hfull := hshift (p - 1) 0 (p - 1) le_rfl (Nat.zero_le _) (by omega)
    have hIcc_range : Finset.Icc 0 (p - 1) = Finset.range p := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc_range, subCat_eq_univ hTree hcard φ hp] at hfull
    have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, Finset.mem_univ v⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    rw [dcValue_iso hiso] at hfull
    omega

private lemma optCost_caterpillarVPTInstance_eq {V : Type u} [Fintype V] {G : SimpleGraph V}
    {p : ℕ} (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    (φ : spineTree G ≃g pathGraph p) (hp : 0 < p) :
    (plainBST (caterpillarVPTInstance (starSizeList G φ)).weightFn
      (caterpillarVPTInstance (starSizeList G φ)).numKeys).cost = vptSum G := by
  classical
  set s := starSizeList G φ
  have hslen : s.length = p := starSizeList_length φ
  rw [plainBST_eq]
  unfold caterpillarVPTInstance
  simp only [OptimalBSTInstance.ofWeight_numKeys, OptimalBSTInstance.optCost_ofWeight_eq, hslen]
  let w : ℕ → ℕ → ℕ := fun a b => ∑ m ∈ Finset.Ico a b, s.getD m 0
  let leaf : ℕ → ℕ := fun m => s.getD m 0 - 1
  rw [optCost_top_add w hp (∑ m ∈ Finset.range p, leaf m)]
  have hshift : ∀ (d a b : ℕ), b - a ≤ d → a < b → b ≤ p →
      vptSum (G.induce (subCat G φ a (b - 1) : Set V)) =
        optCost w a b + ∑ m ∈ Finset.Ico a b, leaf m := by
    intro d
    induction d with
    | zero => intro a b hba hab _; omega
    | succ m ih =>
      intro a b hba hab hb
      rw [vptSum_caterpillar_recurrence hTree hcard φ (by omega) (by omega), optCost_eq w hab]
      have hIcc_eq_Ico : Finset.Icc a (b - 1) = Finset.Ico a b := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hsum_eq : ∑ t ∈ Finset.Icc a (b - 1), s.getD t 0 = w a b := by
        rw [hIcc_eq_Ico]
      have hinf_eq : (Finset.Icc a (b - 1)).inf' (Finset.nonempty_Icc.mpr (by omega)) (fun k =>
            (s.getD k 0 - 1) +
              (if a < k then vptSum (G.induce (subCat G φ a (k - 1) : Set V)) else 0) +
              (if k < b - 1 then vptSum (G.induce (subCat G φ (k + 1) (b - 1) : Set V)) else 0)) =
          (Finset.Ico a b).inf' (Finset.nonempty_Ico.mpr hab) (fun k =>
            leaf k +
              (if a < k then vptSum (G.induce (subCat G φ a (k - 1) : Set V)) else 0) +
              (if k < b - 1 then vptSum (G.induce (subCat G φ (k + 1) (b - 1) : Set V)) else 0)) :=
        Finset.inf'_congr _ hIcc_eq_Ico fun _ _ => rfl
      have hleaf_split : ∀ k ∈ Finset.Ioc a b,
          ∑ t ∈ Finset.Ico a b, leaf t =
            leaf (k - 1) + (∑ t ∈ Finset.Ico a (k - 1), leaf t) +
              (∑ t ∈ Finset.Ico k b, leaf t) := by
        intro k hk
        rcases Finset.mem_Ioc.mp hk with ⟨hak, hkb⟩
        have h1 : Finset.Ico a b = insert (k - 1) (Finset.Ico a (k - 1) ∪ Finset.Ico k b) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_union]; omega
        have hnotmem : k - 1 ∉ Finset.Ico a (k - 1) ∪ Finset.Ico k b := by
          simp only [Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.Ico a (k - 1)) (Finset.Ico k b) := by
          rw [Finset.disjoint_left]; intro t h1' h2'
          simp only [Finset.mem_Ico] at h1' h2'; omega
        rw [h1, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
        omega
      have hterm_shift : ∀ k ∈ Finset.Ioc a b,
          leaf (k - 1) +
            (if a < k - 1 then vptSum (G.induce (subCat G φ a (k - 1 - 1) : Set V)) else 0) +
            (if k - 1 < b - 1 then
              vptSum (G.induce (subCat G φ (k - 1 + 1) (b - 1) : Set V)) else 0) =
            splitCost w a b k + ∑ t ∈ Finset.Ico a b, leaf t := by
        intro k hk
        rcases Finset.mem_Ioc.mp hk with ⟨hak, hkb⟩
        have hL : (if a < k - 1 then
              vptSum (G.induce (subCat G φ a (k - 1 - 1) : Set V)) else 0) =
            optCost w a (k - 1) + ∑ t ∈ Finset.Ico a (k - 1), leaf t := by
          split_ifs with h1
          · exact ih a (k - 1) (by omega) h1 (by omega)
          · rw [optCost_of_le w (by omega), Finset.Ico_eq_empty (by omega), Finset.sum_empty]
            rfl
        have hR : (if k - 1 < b - 1 then
              vptSum (G.induce (subCat G φ (k - 1 + 1) (b - 1) : Set V)) else 0) =
            optCost w k b + ∑ t ∈ Finset.Ico k b, leaf t := by
          split_ifs with h2
          · rw [show k - 1 + 1 = k by omega]
            exact ih k b (by omega) (by omega) hb
          · rw [optCost_of_le w (by omega), Finset.Ico_eq_empty (by omega), Finset.sum_empty]
            rfl
        rw [hL, hR, splitCost, hleaf_split k hk]
        omega
      have hrew_inf : (Finset.Ico a b).inf' (Finset.nonempty_Ico.mpr hab) (fun k =>
            leaf k +
              (if a < k then vptSum (G.induce (subCat G φ a (k - 1) : Set V)) else 0) +
              (if k < b - 1 then vptSum (G.induce (subCat G φ (k + 1) (b - 1) : Set V)) else 0)) =
          (Finset.Ioc a b).inf' (Finset.nonempty_Ioc.mpr hab) (splitCost w a b) +
            ∑ t ∈ Finset.Ico a b, leaf t := by
        apply le_antisymm
        · rw [inf'_add_right']
          refine Finset.le_inf' _ _ fun k hk => ?_
          rcases Finset.mem_Ioc.mp hk with ⟨hak, hkb⟩
          have hk' : k - 1 ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          exact (Finset.inf'_le _ hk').trans_eq (hterm_shift k hk)
        · rw [inf'_add_right']
          refine Finset.le_inf' _ _ fun k hk => ?_
          rcases Finset.mem_Ico.mp hk with ⟨hak, hkb⟩
          have hk' : k + 1 ∈ Finset.Ioc a b := Finset.mem_Ioc.mpr ⟨by omega, hkb⟩
          refine (Finset.inf'_le _ hk').trans_eq ?_
          have h := (hterm_shift (k + 1) hk').symm
          rw [Nat.add_sub_cancel] at h
          exact h
      rw [hsum_eq, hinf_eq, hrew_inf]
      omega
  have hfull := hshift p 0 p le_rfl hp le_rfl
  have hIco_range : Finset.Ico 0 p = Finset.range p := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_range]; omega
  rw [hIco_range, subCat_eq_univ hTree hcard φ hp] at hfull
  have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [vptSum_iso hiso] at hfull
  omega

/-- Every finite caterpillar `G` admits a star-size list `s` (with `1 ≤ s.length`, `s.sum = |V|`,
and `s.length ≤ |V|`) whose `caterpillarDCInstance` and `caterpillarVPTInstance` match `dcValue G`
and `vptSum G` exactly. -/
theorem exists_caterpillar_starSizeList {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hcat : IsCaterpillar G) :
    ∃ s : List ℕ,
      (3 ≤ Fintype.card V →
        ∃ φ : spineTree G ≃g pathGraph (Fintype.card {v : V // v ∈ spineVertices G}),
          s = starSizeList G φ) ∧
      (Fintype.card V < 3 → s = [Fintype.card V]) ∧
      1 ≤ s.length ∧ s.length ≤ Fintype.card V ∧ s.sum = Fintype.card V ∧
      (plainBST (caterpillarDCInstance s).weightFn (caterpillarDCInstance s).numKeys).cost =
        dcValue G ∧
      (plainBST (caterpillarVPTInstance s).weightFn (caterpillarVPTInstance s).numKeys).cost =
        vptSum G := by
  classical
  rcases isCaterpillar_iff.mp hcat with ⟨hTree, hpath⟩
  by_cases hcard : 3 ≤ Fintype.card V
  · rcases isPathGraph_iff.mp hpath with ⟨φ⟩
    set p := Fintype.card {v : V // v ∈ spineVertices G}
    have hp : 0 < p := by
      obtain ⟨v, hv⟩ := spineVertices_nonempty_of_isTree hTree hcard
      exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
    refine ⟨starSizeList G φ, fun _ => ⟨φ, rfl⟩, fun h => absurd hcard (by omega), ?_, ?_, ?_,
      optCost_caterpillarDCInstance_eq hTree hcard φ hp,
      optCost_caterpillarVPTInstance_eq hTree hcard φ hp⟩
    · rw [starSizeList_length φ]; omega
    · rw [starSizeList_length φ]
      have hp_card : p = (spineVertices G).card := Fintype.card_coe (spineVertices G)
      rw [hp_card]
      exact (Finset.card_le_univ (spineVertices G)).trans_eq Finset.card_univ
    · have hcard_tot := subCat_card hTree hcard φ (a := 0) (b := p - 1) (by omega)
      rw [subCat_eq_univ hTree hcard φ hp, Finset.card_univ] at hcard_tot
      have hIcc : Finset.Icc 0 (p - 1) = Finset.range p := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_range]; omega
      rw [hIcc] at hcard_tot
      have hsum : (starSizeList G φ).sum =
          ∑ m ∈ Finset.range p, (starSizeList G φ).getD m 0 := by
        rw [list_sum_eq_sum_range_getD, starSizeList_length φ]
      exact hsum.trans hcard_tot.symm
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hTree.connected.nonempty
    have hstar : IsStar G := by
      by_contra hns
      obtain ⟨e, he⟩ := (not_isStar_iff_exists_internalEdge hTree).mp hns
      rcases isInternalEdge_iff.mp he with ⟨_, u, _, rfl, hu, _⟩
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun z hz =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u z).mp hz).ne.symm, Finset.mem_univ _⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hle
      rw [SimpleGraph.degree] at hu
      omega
    refine ⟨[Fintype.card V], fun h => absurd h hcard, fun _ => rfl, le_rfl, hpos, by simp, ?_, ?_⟩
    · rw [plainBST_eq]
      unfold caterpillarDCInstance
      simp only [List.length_singleton, le_refl, ↓reduceIte, OptimalBSTInstance.ofWeight_numKeys,
        OptimalBSTInstance.optCost_ofWeight_eq, List.getD_cons_zero]
      rw [optCost_eq _ Nat.zero_lt_one, dcValue_of_isStar hstar]
      have hIoc1 : Finset.Ioc 0 1 = {1} := by ext x; simp
      have hinf : (Finset.Ioc 0 1).inf' (Finset.nonempty_Ioc.mpr Nat.zero_lt_one)
          (splitCost (fun _ _ => Fintype.card V * (Fintype.card V + 1) / 2 - 1) 0 1) = 0 := by
        rw [Finset.inf'_congr _ hIoc1 (fun _ _ => rfl), Finset.inf'_singleton, splitCost,
          Nat.sub_self, optCost_of_le _ le_rfl, optCost_of_le _ le_rfl]
        rfl
      rw [hinf, add_zero]
    · rw [plainBST_eq]
      unfold caterpillarVPTInstance
      simp only [List.length_singleton, OptimalBSTInstance.ofWeight_numKeys,
        OptimalBSTInstance.optCost_ofWeight_eq]
      rw [optCost_eq _ Nat.zero_lt_one, vptSum_of_isStar hstar]
      have hIoc1 : Finset.Ioc 0 1 = {1} := by ext x; simp
      have hIco1 : Finset.Ico 0 1 = {0} := by ext x; simp
      let wV : ℕ → ℕ → ℕ := fun a b =>
        (if a = 0 ∧ b = 1 then ∑ m ∈ Finset.range 1, ([Fintype.card V].getD m 0 - 1) else 0) +
          ∑ m ∈ Finset.Ico a b, [Fintype.card V].getD m 0
      have hinf : (Finset.Ioc 0 1).inf' (Finset.nonempty_Ioc.mpr Nat.zero_lt_one)
          (splitCost wV 0 1) = 0 := by
        rw [Finset.inf'_congr _ hIoc1 (fun _ _ => rfl), Finset.inf'_singleton, splitCost,
          Nat.sub_self, optCost_of_le _ le_rfl, optCost_of_le _ le_rfl]
        rfl
      change wV 0 1 + (Finset.Ioc 0 1).inf' (Finset.nonempty_Ioc.mpr Nat.zero_lt_one)
          (splitCost wV 0 1) = 2 * Fintype.card V - 1
      rw [hinf, add_zero]
      simp only [wV, hIco1, Finset.range_one, Finset.sum_singleton, List.getD_cons_zero,
        ↓reduceIte, and_self]
      omega

/-- **Theorem** (`thm:caterpillar`, `main.tex:555-569`):
for every finite caterpillar `G`, its star-chain encoding `s` (`starSizeList G φ` along a spine
path isomorphism `φ` when `3 ≤ |V|`, or `[|V|]` when `|V| < 3`) feeds directly into
`caterpillarDCInstance s`, and `plainBSTProgram` computes `dcValue G` in at most
`17 * (|V| + 1)³` Word-RAM instructions at every fitting word width. -/
theorem dcValue_caterpillar_wordRAM_cubic {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hcat : IsCaterpillar G) :
    ∃ s : List ℕ,
      (3 ≤ Fintype.card V →
        ∃ φ : spineTree G ≃g pathGraph (Fintype.card {v : V // v ∈ spineVertices G}),
          s = starSizeList G φ) ∧
      (Fintype.card V < 3 → s = [Fintype.card V]) ∧
      (caterpillarDCInstance s).numKeys ≤ Fintype.card V ∧
      (∀ w, (caterpillarDCInstance s).FitsWidth w →
        ∃ steps, Executes w plainBSTProgram (.init (caterpillarDCInstance s).encode)
          (dcValue G) steps ∧ steps ≤ 17 * (Fintype.card V + 1) ^ 3) := by
  obtain ⟨s, hs3, hslt, _, hslen, _, hDC, _⟩ := exists_caterpillar_starSizeList hcat
  have hnk : (caterpillarDCInstance s).numKeys ≤ Fintype.card V := by
    unfold caterpillarDCInstance
    split_ifs with h1
    · simp only [OptimalBSTInstance.ofWeight_numKeys]
      exact Fintype.card_pos_iff.mpr (isCaterpillar_iff.mp hcat).1.connected.nonempty
    · simp only [OptimalBSTInstance.ofWeight_numKeys]; omega
  refine ⟨s, hs3, hslt, hnk, fun w hw => ?_⟩
  obtain ⟨steps, hexec, htime⟩ :=
    computesInTime_plainBST (caterpillarDCInstance s) w hw hw.inputFits
  dsimp only at hexec htime
  rw [hDC] at hexec
  exact ⟨steps, hexec, htime.trans (Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left (by omega) 3))⟩

/-- **Companion `O(n³)` Word-RAM algorithm for `VPT-sum` on caterpillars** (`main.tex:594`):
for every finite caterpillar `G`, its star-chain encoding `s` (`starSizeList G φ` along a spine
path isomorphism `φ` when `3 ≤ |V|`, or `[|V|]` when `|V| < 3`) feeds directly into
`caterpillarVPTInstance s`, and `plainBSTProgram` computes `vptSum G` in at most
`17 * (|V| + 1)³` Word-RAM instructions at every fitting word width. -/
theorem vptSum_caterpillar_wordRAM_cubic {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hcat : IsCaterpillar G) :
    ∃ s : List ℕ,
      (3 ≤ Fintype.card V →
        ∃ φ : spineTree G ≃g pathGraph (Fintype.card {v : V // v ∈ spineVertices G}),
          s = starSizeList G φ) ∧
      (Fintype.card V < 3 → s = [Fintype.card V]) ∧
      (caterpillarVPTInstance s).numKeys ≤ Fintype.card V ∧
      (∀ w, (caterpillarVPTInstance s).FitsWidth w →
        ∃ steps, Executes w plainBSTProgram (.init (caterpillarVPTInstance s).encode)
          (vptSum G) steps ∧ steps ≤ 17 * (Fintype.card V + 1) ^ 3) := by
  obtain ⟨s, hs3, hslt, _, hslen, _, _, hVPT⟩ := exists_caterpillar_starSizeList hcat
  have hnk : (caterpillarVPTInstance s).numKeys ≤ Fintype.card V := by
    simpa [caterpillarVPTInstance] using hslen
  refine ⟨s, hs3, hslt, hnk, fun w hw => ?_⟩
  obtain ⟨steps, hexec, htime⟩ :=
    computesInTime_plainBST (caterpillarVPTInstance s) w hw hw.inputFits
  dsimp only at hexec htime
  rw [hVPT] at hexec
  exact ⟨steps, hexec, htime.trans (Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left (by omega) 3))⟩

end Papers.arxiv_2105_12093
