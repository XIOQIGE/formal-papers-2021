module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Millichap, Fabian Salinas,
   "Embedding Grid Graphs on Surfaces", arXiv:2104.12270, https://arxiv.org/abs/2104.12270, DOI:
   https://doi.org/10.1007/s00373-022-02488-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12270.Defs
public import Papers.arxiv_2104_12270.LowerMinors
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.BlockAdditivity

import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Block Decomposition of $T_n$ and Genus Lower Bounds

Formalizes Lemma `lem:Kngraph` (the complete block decomposition of the $K_{3,3}$-chain `T_n` and
the formula `γ(T_n) = n`) and Lemma `lem:genuslowerbound` (`⌊α/2⌋ ≤ γ(Γ) ≤ γ(G(α, 2, 1))`, plus
the stacked lower bound `(α₁ / 2) * (α₂ / 2) ≤ γ(G(α₁, α₂, 1))`) of Millichap and Salinas.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_12270

section ChainBlockDecomposition

private def copyTailVert (d : ℕ) : Fin 3 ⊕ Fin 3 :=
  if d = 0 then .inl 0
  else if d = 1 then .inl 1
  else if d = 2 then .inr 0
  else if d = 3 then .inr 1
  else if d = 4 then .inr 2
  else .inl 2

private lemma chainK33CopyMap_copyTailVert {n : ℕ} (j : Fin n) {d : ℕ} (hd : d ≤ 5) :
    (chainK33CopyMap n j (copyTailVert d)).val = 5 * j.val + d := by
  simp only [copyTailVert]
  rcases Nat.lt_or_eq_of_le hd with hlt | rfl
  · interval_cases d <;> simp
  · simp

private lemma copyTailVert_chainK33CopyMap {n : ℕ} (j : Fin n) (a : Fin 3 ⊕ Fin 3) :
    copyTailVert ((chainK33CopyMap n j a).val - 5 * j.val) = a := by
  rcases a with ⟨i, hi⟩ | ⟨r, hr⟩
  · interval_cases i <;> simp [copyTailVert, chainK33CopyMap_val]
  · interval_cases r <;> simp [copyTailVert, chainK33CopyMap_val]

/-- Each copy `Set.range (chainK33CopyEmb n j)` in `chainK33Graph n` induces a graph
isomorphic to `k33Graph`. -/
def chainK33Graph_induce_block_iso (n : ℕ) (j : Fin n) :
    (chainK33Graph n).induce (Set.range (chainK33CopyEmb n j)) ≃g k33Graph where
  toFun u := copyTailVert (u.1.val - 5 * j.val)
  invFun a := ⟨chainK33CopyEmb n j a, ⟨a, rfl⟩⟩
  left_inv u := by
    have hmem := (mem_range_chainK33CopyEmb_iff n j u.1).mp u.2
    refine Subtype.ext (Fin.ext ?_)
    change (chainK33CopyEmb n j (copyTailVert (u.1.val - 5 * j.val))).val = u.1.val
    rw [chainK33CopyEmb_apply, chainK33CopyMap_copyTailVert j (by omega)]
    omega
  right_inv a := by
    change copyTailVert ((chainK33CopyEmb n j a).val - 5 * j.val) = a
    rw [chainK33CopyEmb_apply]
    exact copyTailVert_chainK33CopyMap j a
  map_rel_iff' {u v} := by
    have hmemu := (mem_range_chainK33CopyEmb_iff n j u.1).mp u.2
    have hmemv := (mem_range_chainK33CopyEmb_iff n j v.1).mp v.2
    have hu : chainK33CopyEmb n j (copyTailVert (u.1.val - 5 * j.val)) = u.1 := Fin.ext (by
      rw [chainK33CopyEmb_apply, chainK33CopyMap_copyTailVert j (by omega)]
      omega)
    have hv : chainK33CopyEmb n j (copyTailVert (v.1.val - 5 * j.val)) = v.1 := Fin.ext (by
      rw [chainK33CopyEmb_apply, chainK33CopyMap_copyTailVert j (by omega)]
      omega)
    change k33Graph.Adj (copyTailVert (u.1.val - 5 * j.val))
        (copyTailVert (v.1.val - 5 * j.val)) ↔
      ((chainK33Graph n).induce (Set.range (chainK33CopyEmb n j))).Adj u v
    rw [SimpleGraph.induce_adj]
    conv_rhs => rw [← hu, ← hv]
    exact (chainK33CopyEmb n j).map_rel_iff.symm

private lemma k33Graph_adj_inl_inr (i r : Fin 3) : k33Graph.Adj (.inl i) (.inr r) := by
  change (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr r)
  simp

private lemma k33Graph_adj_inr_inl (r i : Fin 3) : k33Graph.Adj (.inr r) (.inl i) := by
  change (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr r) (.inl i)
  simp

private lemma k33Graph_exists_walk_avoid (x a b : Fin 3 ⊕ Fin 3)
    (hax : a ≠ x) (hbx : b ≠ x) : ∃ p : k33Graph.Walk a b, x ∉ p.support := by
  rcases a with i₁ | r₁ <;> rcases b with i₂ | r₂
  · let r : Fin 3 := if x = .inr 0 then 1 else 0
    have hrx : Sum.inr r ≠ x := by
      dsimp only [r]
      split_ifs with hx
      · rw [hx]; decide
      · exact Ne.symm hx
    refine ⟨SimpleGraph.Walk.cons (k33Graph_adj_inl_inr i₁ r)
      (SimpleGraph.Walk.cons (k33Graph_adj_inr_inl r i₂) .nil), ?_⟩
    simp [hax.symm, hbx.symm, hrx.symm]
  · exact ⟨SimpleGraph.Walk.cons (k33Graph_adj_inl_inr i₁ r₂) .nil, by simp [hax.symm, hbx.symm]⟩
  · exact ⟨SimpleGraph.Walk.cons (k33Graph_adj_inr_inl r₁ i₂) .nil, by simp [hax.symm, hbx.symm]⟩
  · let i : Fin 3 := if x = .inl 0 then 1 else 0
    have hix : Sum.inl i ≠ x := by
      dsimp only [i]
      split_ifs with hx
      · rw [hx]; decide
      · exact Ne.symm hx
    refine ⟨SimpleGraph.Walk.cons (k33Graph_adj_inr_inl r₁ i)
      (SimpleGraph.Walk.cons (k33Graph_adj_inl_inr i r₂) .nil), ?_⟩
    simp [hax.symm, hbx.symm, hix.symm]

private lemma isBiconnected_k33Graph : k33Graph.IsBiconnected := by
  rw [SimpleGraph.isBiconnected_iff]
  refine ⟨(SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨.inl 0⟩⟩, fun x hx ↦ ?_⟩
  · rcases a with i₁ | r₁ <;> rcases b with i₂ | r₂
    · exact (k33Graph_adj_inl_inr i₁ 0).reachable.trans (k33Graph_adj_inr_inl 0 i₂).reachable
    · exact (k33Graph_adj_inl_inr i₁ r₂).reachable
    · exact (k33Graph_adj_inr_inl r₁ i₂).reachable
    · exact (k33Graph_adj_inr_inl r₁ 0).reachable.trans (k33Graph_adj_inl_inr 0 r₂).reachable
  · rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hx
    obtain ⟨a, b, hax, hbx, _, hall⟩ := hx
    obtain ⟨p, hp⟩ := k33Graph_exists_walk_avoid x a b hax hbx
    exact hp (hall p)

private lemma chainK33Graph_walk_lt {n : ℕ} (j : Fin n) {x y : Fin (5 * n + 1)}
    (p : (chainK33Graph n).Walk x y) (hx : x.val < 5 * j.val)
    (havoid : ∀ z ∈ p.support, z.val ≠ 5 * j.val) : y.val < 5 * j.val := by
  induction p with
  | nil => exact hx
  | @cons u v _ huv q ih =>
    have hv_ne : v.val ≠ 5 * j.val := havoid v (by simp)
    obtain ⟨k, a, b, ha, hb, _⟩ := chainK33Graph_adj.mp huv
    have hku := chainK33CopyMap_ge n k a
    have hkv := chainK33CopyMap_le n k b
    have hxu : (chainK33CopyMap n k a).val = u.val := congrArg Fin.val ha
    have hyv : (chainK33CopyMap n k b).val = v.val := congrArg Fin.val hb
    exact ih (by omega) (fun z hz ↦ havoid z (by simp [hz]))

private lemma chainK33Graph_walk_gt {n : ℕ} (j : Fin n) {x y : Fin (5 * n + 1)}
    (p : (chainK33Graph n).Walk x y) (hx : 5 * j.val + 5 < x.val)
    (havoid : ∀ z ∈ p.support, z.val ≠ 5 * j.val + 5) : 5 * j.val + 5 < y.val := by
  induction p with
  | nil => exact hx
  | @cons u v _ huv q ih =>
    have hv_ne : v.val ≠ 5 * j.val + 5 := havoid v (by simp)
    obtain ⟨k, a, b, ha, hb, _⟩ := chainK33Graph_adj.mp huv
    have hku := chainK33CopyMap_le n k a
    have hkv := chainK33CopyMap_ge n k b
    have hxu : (chainK33CopyMap n k a).val = u.val := congrArg Fin.val ha
    have hyv : (chainK33CopyMap n k b).val = v.val := congrArg Fin.val hb
    exact ih (by omega) (fun z hz ↦ havoid z (by simp [hz]))

/-- Each copy `Set.range (chainK33CopyEmb n j)` is a block of `chainK33Graph n`. -/
theorem isBlock_range_chainK33CopyEmb (n : ℕ) (j : Fin n) :
    (chainK33Graph n).IsBlock (Set.range (chainK33CopyEmb n j)) := by
  have hbi : ((chainK33Graph n).induce (Set.range (chainK33CopyEmb n j))).IsBiconnected :=
    (SimpleGraph.Iso.isBiconnected_iff (chainK33Graph_induce_block_iso n j)).mp
      isBiconnected_k33Graph
  rw [SimpleGraph.isBlock_iff]
  refine ⟨hbi.connected, hbi.not_isCutVertex, fun {C} hC_conn hC_cut hBC ↦ ?_⟩
  refine Set.Subset.antisymm hBC fun w hwC ↦ ?_
  by_contra hwB
  rw [mem_range_chainK33CopyEmb_iff] at hwB
  push Not at hwB
  rcases lt_or_ge w.val (5 * j.val) with hw_lt | hw_ge
  · let c : Fin (5 * n + 1) := chainK33CopyEmb n j (.inl 0)
    let u : Fin (5 * n + 1) := chainK33CopyEmb n j (.inl 1)
    have hcC : c ∈ C := hBC ⟨.inl 0, rfl⟩
    have huC : u ∈ C := hBC ⟨.inl 1, rfl⟩
    have hcval : c.val = 5 * j.val := by simp [c]
    have huval : u.val = 5 * j.val + 1 := by simp [u]
    have hwc : (⟨w, hwC⟩ : C) ≠ ⟨c, hcC⟩ := fun h ↦ by
      have h' := congrArg (fun x : C ↦ x.1.val) h
      dsimp only at h'
      omega
    have huc : (⟨u, huC⟩ : C) ≠ ⟨c, hcC⟩ := fun h ↦ by
      have h' := congrArg (fun x : C ↦ x.1.val) h
      dsimp only at h'
      omega
    obtain ⟨p, hp⟩ :=
      (hC_conn.preconnected ⟨w, hwC⟩ ⟨u, huC⟩).exists_walk_notMem_support_of_not_isCutVertex
        (hC_cut ⟨c, hcC⟩) hwc huc
    let q : (chainK33Graph n).Walk w u := p.map (SimpleGraph.Embedding.induce C).toHom
    have hq : ∀ z ∈ q.support, z.val ≠ 5 * j.val := by
      intro z hz hzv
      have hmem : z ∈ (p.map (SimpleGraph.Embedding.induce C).toHom).support := hz
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
      obtain ⟨y, hy, rfl⟩ := hmem
      exact hp (by convert hy using 1; exact Subtype.ext (Fin.ext (hzv.trans hcval.symm)).symm)
    have hlt := chainK33Graph_walk_lt j q hw_lt hq
    omega
  · have hw_gt : 5 * j.val + 5 < w.val := hwB hw_ge
    let c : Fin (5 * n + 1) := chainK33CopyEmb n j (.inl 2)
    let u : Fin (5 * n + 1) := chainK33CopyEmb n j (.inl 0)
    have hcC : c ∈ C := hBC ⟨.inl 2, rfl⟩
    have huC : u ∈ C := hBC ⟨.inl 0, rfl⟩
    have hcval : c.val = 5 * j.val + 5 := by simp [c]
    have huval : u.val = 5 * j.val := by simp [u]
    have hwc : (⟨w, hwC⟩ : C) ≠ ⟨c, hcC⟩ := fun h ↦ by
      have h' := congrArg (fun x : C ↦ x.1.val) h
      dsimp only at h'
      omega
    have huc : (⟨u, huC⟩ : C) ≠ ⟨c, hcC⟩ := fun h ↦ by
      have h' := congrArg (fun x : C ↦ x.1.val) h
      dsimp only at h'
      omega
    obtain ⟨p, hp⟩ :=
      (hC_conn.preconnected ⟨w, hwC⟩ ⟨u, huC⟩).exists_walk_notMem_support_of_not_isCutVertex
        (hC_cut ⟨c, hcC⟩) hwc huc
    let q : (chainK33Graph n).Walk w u := p.map (SimpleGraph.Embedding.induce C).toHom
    have hq : ∀ z ∈ q.support, z.val ≠ 5 * j.val + 5 := by
      intro z hz hzv
      have hmem : z ∈ (p.map (SimpleGraph.Embedding.induce C).toHom).support := hz
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
      obtain ⟨y, hy, rfl⟩ := hmem
      exact hp (by convert hy using 1; exact Subtype.ext (Fin.ext (hzv.trans hcval.symm)).symm)
    have hgt := chainK33Graph_walk_gt j q hw_gt hq
    omega

/-- For `1 ≤ n`, every block of `chainK33Graph n` is the vertex image of a unique copy of
`K_{3,3}`. -/
theorem isBlock_chainK33Graph_iff {n : ℕ} (hn : 1 ≤ n) (B : Set (Fin (5 * n + 1))) :
    (chainK33Graph n).IsBlock B ↔ ∃ j : Fin n, B = Set.range (chainK33CopyEmb n j) := by
  constructor
  · intro hB
    obtain ⟨u, huB⟩ := hB.nonempty
    have hnotiso : ¬ (chainK33Graph n).IsIsolated u := by
      have hlt := u.isLt
      obtain ⟨j, hj⟩ : ∃ j : Fin n, u ∈ Set.range (chainK33CopyEmb n j) := by
        by_cases hu : u.val = 5 * n
        · refine ⟨⟨n - 1, by omega⟩, ?_⟩
          rw [mem_range_chainK33CopyEmb_iff]
          dsimp only
          omega
        · refine ⟨⟨u.val / 5, by omega⟩, ?_⟩
          rw [mem_range_chainK33CopyEmb_iff]
          dsimp only
          omega
      obtain ⟨a, ha⟩ := hj
      rcases a with i | r
      · intro hiso
        exact hiso (w := chainK33CopyEmb n j (.inr 0))
          (ha ▸ (chainK33CopyEmb n j).map_rel_iff.mpr (by simp))
      · intro hiso
        exact hiso (w := chainK33CopyEmb n j (.inl 0))
          (ha ▸ (chainK33CopyEmb n j).map_rel_iff.mpr (by simp))
    obtain ⟨v, hvB, huv⟩ := hB.exists_adj_of_not_isIsolated_mem hnotiso huB
    obtain ⟨j, a, b, ha, hb, _⟩ := chainK33Graph_adj.mp huv
    exact ⟨j, hB.eq_of_adj_mem (isBlock_range_chainK33CopyEmb n j) huv huB hvB
      ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩⟩
  · rintro ⟨j, rfl⟩
    exact isBlock_range_chainK33CopyEmb n j

/-- Distinct copy indices yield distinct block vertex sets in `chainK33Graph n`. -/
theorem injective_range_chainK33CopyEmb (n : ℕ) :
    Function.Injective (fun j : Fin n ↦ Set.range (chainK33CopyEmb n j)) := by
  intro j k hjk
  dsimp only at hjk
  have hmem : chainK33CopyEmb n j (.inl 1) ∈ Set.range (chainK33CopyEmb n k) := by
    rw [← hjk]
    exact ⟨.inl 1, rfl⟩
  rw [mem_range_chainK33CopyEmb_iff] at hmem
  simp only [chainK33CopyEmb_apply, chainK33CopyMap_inl_one] at hmem
  exact Fin.ext (by omega)

/-- Equivalence indexing the blocks of `chainK33Graph n` by `Fin n` for `1 ≤ n`. -/
noncomputable def chainK33Graph_blockEquiv (n : ℕ) (hn : 1 ≤ n) :
    Fin n ≃ {B : Set (Fin (5 * n + 1)) // (chainK33Graph n).IsBlock B} :=
  Equiv.ofBijective
    (fun j ↦ ⟨Set.range (chainK33CopyEmb n j), isBlock_range_chainK33CopyEmb n j⟩)
    ⟨fun _ _ h ↦ injective_range_chainK33CopyEmb n (congrArg Subtype.val h),
     fun ⟨B, hB⟩ ↦ let ⟨j, hj⟩ := (isBlock_chainK33Graph_iff hn B).mp hB
       ⟨j, Subtype.ext hj.symm⟩⟩

/-- The orientable combinatorial genus of `T_n` (`chainK33Graph n`) equals `n`. -/
theorem graphGenus_chainK33Graph (n : ℕ) : (chainK33Graph n).graphGenus = n := by
  induction n with
  | zero => rw [chainK33Graph_zero, SimpleGraph.graphGenus_bot]
  | succ m ih =>
    rw [(chainK33Graph_succ_iso_onePointUnionPair m).graphGenus_eq,
      SimpleGraph.graphGenus_onePointUnionPair, ih,
      SimpleGraph.graphGenus_completeBipartiteGraph_fin_three]

/-- Finite instance for the set of blocks of `chainK33Graph n`. -/
noncomputable scoped instance instFintypeChainK33Block (n : ℕ) :
    Fintype {B : Set (Fin (5 * n + 1)) // (chainK33Graph n).IsBlock B} :=
  Fintype.ofFinite _

/-- Complete block decomposition and genus calculation for `T_n` (`lem:Kngraph`). -/
theorem lem_Kngraph (n : ℕ) (hn : 1 ≤ n) :
    (∀ B : {B : Set (Fin (5 * n + 1)) // (chainK33Graph n).IsBlock B},
      Nonempty (((chainK33Graph n).induce B.1) ≃g k33Graph)) ∧
    Fintype.card {B : Set (Fin (5 * n + 1)) // (chainK33Graph n).IsBlock B} = n ∧
    (chainK33Graph n).graphGenus = n := by
  have hblocks : ∀ B : {B : Set (Fin (5 * n + 1)) // (chainK33Graph n).IsBlock B},
      Nonempty (((chainK33Graph n).induce B.1) ≃g k33Graph) := by
    rintro ⟨B, hB⟩
    obtain ⟨j, rfl⟩ := (isBlock_chainK33Graph_iff hn B).mp hB
    exact ⟨chainK33Graph_induce_block_iso n j⟩
  have hcard : Fintype.card {B : Set (Fin (5 * n + 1)) // (chainK33Graph n).IsBlock B} = n := by
    rw [Fintype.card_congr (chainK33Graph_blockEquiv n hn).symm, Fintype.card_fin]
  have hgenus : (chainK33Graph n).graphGenus = n := by
    calc (chainK33Graph n).graphGenus
        = ∑ B : {B : Set (Fin (5 * n + 1)) // (chainK33Graph n).IsBlock B},
            ((chainK33Graph n).induce B.1).graphGenus :=
          SimpleGraph.graphGenus_eq_sum_blocks (chainK33Graph n)
      _ = ∑ _B : {B : Set (Fin (5 * n + 1)) // (chainK33Graph n).IsBlock B}, 1 := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          obtain ⟨e⟩ := hblocks B
          rw [e.graphGenus_eq, SimpleGraph.graphGenus_completeBipartiteGraph_fin_three]
      _ = n := by simp [hcard]
  exact ⟨hblocks, hcard, hgenus⟩

end ChainBlockDecomposition

section GenusLowerBounds

/-- Genus lower bound `⌊α/2⌋ ≤ γ(Γ) ≤ γ(G(α, 2, 1))` for `2 ≤ α` (`lem:genuslowerbound`). -/
theorem lem_genuslowerbound (α : ℕ) (hα : 2 ≤ α) :
    α / 2 ≤ (gammaSubgraph α).graphGenus ∧
      (gammaSubgraph α).graphGenus ≤ (Combinatorics.Grid.gridGraph ![α, 2, 1]).graphGenus := by
  refine ⟨?_, graphGenus_gammaSubgraph_le_gridGraph α⟩
  have hgen := (lem_Kngraph (α / 2) (by omega)).2.2
  have hle := graphGenus_chainK33_le_gammaSubgraph α
  omega

/-- Stacked copy lower bound `(α₁ / 2) * (α₂ / 2) ≤ γ(G(α₁, α₂, 1))`. -/
theorem mul_div_two_le_graphGenus_da_b_one (α₁ α₂ : ℕ) :
    (α₁ / 2) * (α₂ / 2) ≤ (Combinatorics.Grid.gridGraph ![α₁, α₂, 1]).graphGenus := by
  have h := mul_graphGenus_chainK33_le_gridGraph α₁ α₂
  rw [graphGenus_chainK33Graph, Nat.mul_comm] at h
  exact h

end GenusLowerBounds

end Papers.arxiv_2104_12270
