module

/- Source paper attribution (adapted work):
   Adapted from: Ghurumuruhan Ganesan, "Strong Identification Codes for Graphs",
   arXiv:2108.06733 (v1), https://arxiv.org/abs/2108.06733
   (Discrete Mathematics, DOI: https://doi.org/10.1016/j.disc.2021.112475).
   Copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the source preprint; no endorsement by the original author is
   implied.
-/

public import PaperLib.Combinatorics.Domination.Product
public import Papers.arxiv_2108_06733.Basic

/-!
# Block-Chain Matching Gluing for Bounded-Degree Strong Neighborhood Graphs

Deterministic block-gluing construction on dependent disjoint unions `Σ i : Fin T, W i` that links
connected `w`-strong-neighborhood graphs of bounded maximum degree into an arbitrarily large
connected `w`-strong-neighborhood graph while increasing every vertex degree by at most `1`,
formalized under standard Lean axioms.

Given `T` blocks `W 0, ..., W (T - 1)` equipped with connected graphs `G i` satisfying
`Papers.arxiv_2108_06733.HasStrongNeighborhood (G i) w` and distinct port vertices `a i ≠ b i` in
each block, `Papers.arxiv_2108_06733.blockChainGraph G a b` adds the matching of inter-block bridge
edges connecting `⟨i, b i⟩` to `⟨i + 1, a (i + 1)⟩` on top of `SimpleGraph.sigmaGraph G`. Because
`a i ≠ b i`, no vertex is incident to both an incoming and an outgoing bridge edge, so the bridge
graph has maximum degree at most `1` and `blockChainGraph G a b` increases each vertex degree by at
most `1`. Meanwhile, intra-block closed-neighborhood differences are unchanged, and for vertices in
distinct blocks `i ≠ j` the connected-graph bound `w + 2 ≤ ((G i).closedNeighborSet v).ncard`
leaves at least `w + 1` closed neighbors outside any bridge neighbor of `⟨j, u⟩`.

Combining `Papers.arxiv_2108_06733.blockChainGraph` with an equitable partition of `n ≥ M` vertices
into `n / M` blocks of sizes in `[M, 2 * M]` reduces the existence of arbitrarily large
bounded-degree connected `w`-strong-neighborhood graphs to the existence of bounded-size blocks in
`[M, 2 * M]`.

## Main declarations

- **Bridge matching and block-chain graphs**: `Papers.arxiv_2108_06733.blockChainBridgeGraph`,
  `Papers.arxiv_2108_06733.blockChainBridgeGraph_def`,
  `Papers.arxiv_2108_06733.blockChainBridgeGraph_adj`,
  `Papers.arxiv_2108_06733.not_blockChainBridgeGraph_adj_mk_self`,
  `Papers.arxiv_2108_06733.subsingleton_neighborSet_blockChainBridgeGraph`,
  `Papers.arxiv_2108_06733.ncard_neighborSet_blockChainBridgeGraph_le_one`,
  `Papers.arxiv_2108_06733.blockChainGraph`,
  `Papers.arxiv_2108_06733.blockChainGraph_def`,
  `Papers.arxiv_2108_06733.blockChainGraph_adj`,
  `Papers.arxiv_2108_06733.blockChainGraph_adj_mk_self`,
  `Papers.arxiv_2108_06733.ncard_neighborSet_blockChainGraph_le`,
  `Papers.arxiv_2108_06733.maxDegree_blockChainGraph_le`,
  `Papers.arxiv_2108_06733.blockChainGraph_connected`,
  `Papers.arxiv_2108_06733.blockChainGraph_hasStrongNeighborhood`.
- **Equitable block partition and block-to-global reduction**: `Papers.arxiv_2108_06733.blockSize`,
  `Papers.arxiv_2108_06733.blockSize_def`, `Papers.arxiv_2108_06733.le_blockSize`,
  `Papers.arxiv_2108_06733.blockSize_le_two_mul`, `Papers.arxiv_2108_06733.sum_blockSize`,
  `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_of_block_bound`.

## Source correspondence

- `main.tex` (`arXiv:2108.06733v1`), Section 3, Proof of Theorem 2 (lines 516–519):
  - Partition of `{1, ..., n}` (`n ≥ M`) into `T` blocks of sizes `M, ..., M` (`1 ≤ i ≤ T - 1`) and
    `[M, 2 * M]` (`i = T`): `Papers.arxiv_2108_06733.blockSize`,
    `Papers.arxiv_2108_06733.le_blockSize`, `Papers.arxiv_2108_06733.blockSize_le_two_mul`,
    `Papers.arxiv_2108_06733.sum_blockSize`.
  - Inter-block linking preserving connectedness, `w`-strong neighborhoods, and maximum degree
    `≤ Δ₀ + 1`: `Papers.arxiv_2108_06733.blockChainBridgeGraph`,
    `Papers.arxiv_2108_06733.blockChainGraph`,
    `Papers.arxiv_2108_06733.maxDegree_blockChainGraph_le`,
    `Papers.arxiv_2108_06733.blockChainGraph_connected`,
    `Papers.arxiv_2108_06733.blockChainGraph_hasStrongNeighborhood`,
    `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_of_block_bound`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2108_06733

open SimpleGraph

/-! ### 1. Matching-Bridge Chain Graph on `Σ i : Fin T, W i` -/

section BlockChain

/-- On the dependent sum `Σ i : Fin T, W i`, the bridge matching graph connecting port vertex `b i`
of block `i` to port vertex `a j` of the next block `j` whenever `i.val + 1 = j.val`. -/
def blockChainBridgeGraph {T : ℕ} {W : Fin T → Type*} (a b : ∀ i, W i) :
    SimpleGraph (Σ i : Fin T, W i) where
  Adj x y :=
    (x.1.val + 1 = y.1.val ∧ x.2 = b x.1 ∧ y.2 = a y.1) ∨
      (y.1.val + 1 = x.1.val ∧ y.2 = b y.1 ∧ x.2 = a x.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega⟩

/-- Definitional expansion of `SimpleGraph.blockChainBridgeGraph`. -/
theorem blockChainBridgeGraph_def {T : ℕ} {W : Fin T → Type*} (a b : ∀ i, W i) :
    blockChainBridgeGraph a b =
      { Adj := fun x y ↦
          (x.1.val + 1 = y.1.val ∧ x.2 = b x.1 ∧ y.2 = a y.1) ∨
            (y.1.val + 1 = x.1.val ∧ y.2 = b y.1 ∧ x.2 = a x.1)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega⟩ } :=
  rfl

/-- Adjacency characterization of `SimpleGraph.blockChainBridgeGraph`. -/
@[simp, grind =]
theorem blockChainBridgeGraph_adj {T : ℕ} {W : Fin T → Type*} {a b : ∀ i, W i}
    {x y : Σ i : Fin T, W i} :
    (blockChainBridgeGraph a b).Adj x y ↔
      (x.1.val + 1 = y.1.val ∧ x.2 = b x.1 ∧ y.2 = a y.1) ∨
        (y.1.val + 1 = x.1.val ∧ y.2 = b y.1 ∧ x.2 = a x.1) :=
  Iff.rfl

/-- `SimpleGraph.blockChainBridgeGraph` has no edges between vertices in the same block `i`. -/
theorem not_blockChainBridgeGraph_adj_mk_self {T : ℕ} {W : Fin T → Type*} (a b : ∀ i, W i)
    (i : Fin T) (u v : W i) :
    ¬ (blockChainBridgeGraph a b).Adj ⟨i, u⟩ ⟨i, v⟩ := by
  simp only [blockChainBridgeGraph_adj]
  rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> omega

/-- When `a i ≠ b i` in every block `i`, every vertex in `SimpleGraph.blockChainBridgeGraph a b`
has at most one neighbor (`Set.Subsingleton`). -/
theorem subsingleton_neighborSet_blockChainBridgeGraph {T : ℕ} {W : Fin T → Type*}
    {a b : ∀ i, W i} (hab : ∀ i, a i ≠ b i) (x : Σ i : Fin T, W i) :
    ((blockChainBridgeGraph a b).neighborSet x).Subsingleton := by
  rcases x with ⟨i, v⟩
  rintro ⟨j₁, w₁⟩ h₁ ⟨j₂, w₂⟩ h₂
  rw [mem_neighborSet, blockChainBridgeGraph_adj] at h₁ h₂
  dsimp only at h₁ h₂
  rcases h₁ with ⟨hj₁, hvb, hw₁⟩ | ⟨hj₁, hw₁, hva⟩
  · rcases h₂ with ⟨hj₂, -, hw₂⟩ | ⟨-, -, hva⟩
    · have hjeq : j₁ = j₂ := Fin.ext (by omega)
      subst hjeq
      exact Sigma.ext rfl (heq_of_eq (hw₁.trans hw₂.symm))
    · exact (hab i (hva.symm.trans hvb)).elim
  · rcases h₂ with ⟨-, hvb, -⟩ | ⟨hj₂, hw₂, -⟩
    · exact (hab i (hva.symm.trans hvb)).elim
    · have hjeq : j₁ = j₂ := Fin.ext (by omega)
      subst hjeq
      exact Sigma.ext rfl (heq_of_eq (hw₁.trans hw₂.symm))

/-- When `a i ≠ b i` in every block `i`, every neighbor set in
`SimpleGraph.blockChainBridgeGraph a b` has `Set.ncard` at most `1`. -/
theorem ncard_neighborSet_blockChainBridgeGraph_le_one {T : ℕ} {W : Fin T → Type*}
    {a b : ∀ i, W i} (hab : ∀ i, a i ≠ b i) (x : Σ i : Fin T, W i) :
    ((blockChainBridgeGraph a b).neighborSet x).ncard ≤ 1 := by
  rcases ((blockChainBridgeGraph a b).neighborSet x).eq_empty_or_nonempty with hempty | ⟨y, hy⟩
  · simp [hempty]
  · have hsing : (blockChainBridgeGraph a b).neighborSet x = {y} :=
      Set.eq_singleton_iff_unique_mem.mpr
        ⟨hy, fun z hz ↦ subsingleton_neighborSet_blockChainBridgeGraph hab x hz hy⟩
    simp [hsing]

/-- The block-chain graph on `Σ i : Fin T, W i` obtained by taking the disjoint union
`SimpleGraph.sigmaGraph G` together with the inter-block matching
`SimpleGraph.blockChainBridgeGraph a b`. -/
def blockChainGraph {T : ℕ} {W : Fin T → Type*} (G : ∀ i, SimpleGraph (W i))
    (a b : ∀ i, W i) : SimpleGraph (Σ i : Fin T, W i) :=
  sigmaGraph G ⊔ blockChainBridgeGraph a b

/-- Definitional expansion of `SimpleGraph.blockChainGraph`. -/
theorem blockChainGraph_def {T : ℕ} {W : Fin T → Type*} (G : ∀ i, SimpleGraph (W i))
    (a b : ∀ i, W i) :
    blockChainGraph G a b = sigmaGraph G ⊔ blockChainBridgeGraph a b :=
  rfl

/-- Adjacency characterization of `SimpleGraph.blockChainGraph`. -/
@[simp, grind =]
theorem blockChainGraph_adj {T : ℕ} {W : Fin T → Type*} {G : ∀ i, SimpleGraph (W i)}
    {a b : ∀ i, W i} {x y : Σ i : Fin T, W i} :
    (blockChainGraph G a b).Adj x y ↔
      (sigmaGraph G).Adj x y ∨ (blockChainBridgeGraph a b).Adj x y :=
  Iff.rfl

/-- Within a single block `i`, adjacency in `SimpleGraph.blockChainGraph G a b` coincides with
adjacency in `G i`. -/
@[grind =]
theorem blockChainGraph_adj_mk_self {T : ℕ} {W : Fin T → Type*} (G : ∀ i, SimpleGraph (W i))
    (a b : ∀ i, W i) (i : Fin T) (u v : W i) :
    (blockChainGraph G a b).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v := by
  rw [blockChainGraph_adj, sigmaGraph_adj_mk_mk]
  simp

private lemma neighborSet_sigmaGraph_mk {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (i : ι) (v : W i) :
    (sigmaGraph G).neighborSet ⟨i, v⟩ = Sigma.mk i '' (G i).neighborSet v := by
  ext ⟨j, w⟩
  simp only [mem_neighborSet, sigmaGraph_adj_mk, Set.mem_image]
  refine ⟨fun ⟨h, hadj⟩ ↦ ?_, fun ⟨z, hz, heq⟩ ↦ ?_⟩
  · subst h
    exact ⟨w, hadj, rfl⟩
  · cases heq
    exact ⟨rfl, hz⟩

/-- When `a j ≠ b j` in every block `j`, each vertex `⟨i, v⟩` has at most one more neighbor in
`SimpleGraph.blockChainGraph G a b` than `v` has in `G i`. -/
theorem ncard_neighborSet_blockChainGraph_le {T : ℕ} {W : Fin T → Type*}
    (G : ∀ i, SimpleGraph (W i)) {a b : ∀ i, W i} (hab : ∀ i, a i ≠ b i)
    (i : Fin T) (v : W i) :
    ((blockChainGraph G a b).neighborSet ⟨i, v⟩).ncard ≤ ((G i).neighborSet v).ncard + 1 := by
  rw [blockChainGraph_def, neighborSet_sup]
  calc
    ((sigmaGraph G).neighborSet ⟨i, v⟩ ∪ (blockChainBridgeGraph a b).neighborSet ⟨i, v⟩).ncard
      ≤ ((sigmaGraph G).neighborSet ⟨i, v⟩).ncard +
          ((blockChainBridgeGraph a b).neighborSet ⟨i, v⟩).ncard :=
        Set.ncard_union_le _ _
    _ = ((G i).neighborSet v).ncard +
          ((blockChainBridgeGraph a b).neighborSet ⟨i, v⟩).ncard := by
        rw [neighborSet_sigmaGraph_mk, Set.ncard_image_of_injective _ sigma_mk_injective]
    _ ≤ ((G i).neighborSet v).ncard + 1 :=
        Nat.add_le_add_left (ncard_neighborSet_blockChainBridgeGraph_le_one hab ⟨i, v⟩) _

/-- If `1 ≤ T`, `a i ≠ b i` in every block, and each block graph `G i` has maximum degree at most
`B`, then `SimpleGraph.blockChainGraph G a b` has maximum degree at most `B + 1`. -/
theorem maxDegree_blockChainGraph_le {T : ℕ} {W : Fin T → Type*} [∀ i, Fintype (W i)]
    {G : ∀ i, SimpleGraph (W i)} {a b : ∀ i, W i} {B : ℝ}
    (hT : 1 ≤ T) (hab : ∀ i, a i ≠ b i)
    (hmax : ∀ i, ∀ [DecidableRel (G i).Adj], ((G i).maxDegree : ℝ) ≤ B)
    [DecidableRel (blockChainGraph G a b).Adj] :
    ((blockChainGraph G a b).maxDegree : ℝ) ≤ B + 1 := by
  let i₀ : Fin T := ⟨0, by omega⟩
  let _ : Nonempty (Σ i : Fin T, W i) := ⟨⟨i₀, a i₀⟩⟩
  obtain ⟨⟨i, v⟩, hdeg_eq⟩ := (blockChainGraph G a b).exists_maximal_degree_vertex
  let _ : DecidableRel (G i).Adj := Classical.decRel (G i).Adj
  have hnat : (blockChainGraph G a b).maxDegree ≤ (G i).maxDegree + 1 := by
    rw [hdeg_eq, ← (blockChainGraph G a b).ncard_neighborSet ⟨i, v⟩]
    calc
      ((blockChainGraph G a b).neighborSet ⟨i, v⟩).ncard
        ≤ ((G i).neighborSet v).ncard + 1 := ncard_neighborSet_blockChainGraph_le G hab i v
      _ = (G i).degree v + 1 := by rw [(G i).ncard_neighborSet v]
      _ ≤ (G i).maxDegree + 1 := Nat.add_le_add_right ((G i).degree_le_maxDegree v) 1
  have hcast : ((blockChainGraph G a b).maxDegree : ℝ) ≤ ((G i).maxDegree : ℝ) + 1 := by
    exact_mod_cast hnat
  have hbi : ((G i).maxDegree : ℝ) ≤ B := hmax i
  linarith

private def blockInclusionHom {T : ℕ} {W : Fin T → Type*} (G : ∀ i, SimpleGraph (W i))
    (a b : ∀ i, W i) (i : Fin T) : G i →g blockChainGraph G a b where
  toFun v := ⟨i, v⟩
  map_rel' hadj := (blockChainGraph_adj_mk_self G a b i _ _).mpr hadj

/-- When `1 ≤ T` and every block graph `G i` is connected, `SimpleGraph.blockChainGraph G a b` is
connected. -/
theorem blockChainGraph_connected {T : ℕ} {W : Fin T → Type*} {G : ∀ i, SimpleGraph (W i)}
    {a b : ∀ i, W i} (hT : 1 ≤ T) (hconn : ∀ i, (G i).Connected) :
    (blockChainGraph G a b).Connected := by
  have hin_block (i : Fin T) (u v : W i) :
      (blockChainGraph G a b).Reachable ⟨i, u⟩ ⟨i, v⟩ :=
    Reachable.map (blockInclusionHom G a b i) (hconn i u v)
  have hchain :
      ∀ (d : ℕ) (i j : Fin T), i.val ≤ j.val → j.val - i.val = d →
        (blockChainGraph G a b).Reachable ⟨i, a i⟩ ⟨j, a j⟩ := by
    intro d
    induction d with
    | zero =>
      intro i j hij hdiff
      have heq : i = j := Fin.ext (by omega)
      subst heq
      exact Reachable.rfl
    | succ d ih =>
      intro i j hij hdiff
      let i' : Fin T := ⟨i.val + 1, by omega⟩
      have hstep1 : (blockChainGraph G a b).Reachable ⟨i, a i⟩ ⟨i, b i⟩ :=
        hin_block i (a i) (b i)
      have hstep2 : (blockChainGraph G a b).Reachable ⟨i, b i⟩ ⟨i', a i'⟩ :=
        Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      have hrest : (blockChainGraph G a b).Reachable ⟨i', a i'⟩ ⟨j, a j⟩ :=
        ih i' j (by dsimp [i']; omega) (by dsimp [i']; omega)
      exact (hstep1.trans hstep2).trans hrest
  let _ : Nonempty (Σ i : Fin T, W i) := ⟨⟨⟨0, by omega⟩, a ⟨0, by omega⟩⟩⟩
  refine ⟨fun ⟨i, u⟩ ⟨j, v⟩ ↦ ?_⟩
  have hij_ports : (blockChainGraph G a b).Reachable ⟨i, a i⟩ ⟨j, a j⟩ := by
    rcases le_total i.val j.val with hij | hji
    · exact hchain (j.val - i.val) i j hij rfl
    · exact (hchain (i.val - j.val) j i hji rfl).symm
  exact (hin_block i u (a i)).trans (hij_ports.trans (hin_block j (a j) v))

/-- If every block `W i` is finite, `a i ≠ b i` in every block, and each block graph `G i` is
connected and satisfies `HasStrongNeighborhood (G i) w`, then
`blockChainGraph G a b` satisfies `HasStrongNeighborhood (blockChainGraph G a b) w`. -/
theorem blockChainGraph_hasStrongNeighborhood {T : ℕ} {W : Fin T → Type*} [∀ i, Finite (W i)]
    {G : ∀ i, SimpleGraph (W i)} {a b : ∀ i, W i} {w : ℕ}
    (hab : ∀ i, a i ≠ b i) (hconn : ∀ i, (G i).Connected)
    (hstrong : ∀ i, HasStrongNeighborhood (G i) w) :
    HasStrongNeighborhood (blockChainGraph G a b) w := by
  rintro ⟨i, v⟩ ⟨j, u⟩ hne
  by_cases hij : i = j
  · subst hij
    have hvu : v ≠ u := fun h ↦ hne (congrArg (Sigma.mk i) h)
    let S : Set (Σ k : Fin T, W k) :=
      Sigma.mk i '' ((G i).closedNeighborSet v \ (G i).closedNeighborSet u)
    have hsub :
        S ⊆ (blockChainGraph G a b).closedNeighborSet ⟨i, v⟩ \
          (blockChainGraph G a b).closedNeighborSet ⟨i, u⟩ := by
      rintro _ ⟨z, ⟨hzv, hzu⟩, rfl⟩
      rw [Set.mem_sdiff, mem_closedNeighborSet, mem_closedNeighborSet,
        blockChainGraph_adj_mk_self, blockChainGraph_adj_mk_self]
      rw [mem_closedNeighborSet] at hzv hzu
      refine ⟨hzv.imp (congrArg (Sigma.mk i)) id, ?_⟩
      rintro (heq | hadj)
      · exact hzu (Or.inl (sigma_mk_injective heq))
      · exact hzu (Or.inr hadj)
    calc
      w ≤ ((G i).closedNeighborSet v \ (G i).closedNeighborSet u).ncard := hstrong i hvu
      _ = S.ncard := (Set.ncard_image_of_injective _ sigma_mk_injective).symm
      _ ≤ ((blockChainGraph G a b).closedNeighborSet ⟨i, v⟩ \
            (blockChainGraph G a b).closedNeighborSet ⟨i, u⟩).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
  · let _ : Nontrivial (W i) := ⟨⟨a i, b i, hab i⟩⟩
    have hclosed_ge : w + 2 ≤ ((G i).closedNeighborSet v).ncard :=
      (hstrong i).add_two_le_ncard_closedNeighborSet_of_connected (hconn i) v
    let B : Set (W i) := {z : W i | (blockChainBridgeGraph a b).Adj ⟨j, u⟩ ⟨i, z⟩}
    have hB_sub : B.Subsingleton := by
      intro z₁ hz₁ z₂ hz₂
      simp only [B, Set.mem_ofPred_eq, blockChainBridgeGraph_adj] at hz₁ hz₂
      rcases hz₁ with ⟨hj1, -, hz₁a⟩ | ⟨hi1, hz₁b, -⟩
      · rcases hz₂ with ⟨-, -, hz₂a⟩ | ⟨hi1, -, -⟩
        · exact hz₁a.trans hz₂a.symm
        · omega
      · rcases hz₂ with ⟨hj1, -, -⟩ | ⟨-, hz₂b, -⟩
        · omega
        · exact hz₁b.trans hz₂b.symm
    have hB_le : B.ncard ≤ 1 := by
      rcases B.eq_empty_or_nonempty with hempty | ⟨z₀, hz₀⟩
      · simp [hempty]
      · have hsing : B = {z₀} :=
          Set.eq_singleton_iff_unique_mem.mpr ⟨hz₀, fun z hz ↦ hB_sub hz hz₀⟩
        simp [hsing]
    have hsdiff_ge : w ≤ ((G i).closedNeighborSet v \ B).ncard := by
      have hle := Set.le_ncard_sdiff B ((G i).closedNeighborSet v) (Set.toFinite B)
      omega
    let S : Set (Σ k : Fin T, W k) := Sigma.mk i '' ((G i).closedNeighborSet v \ B)
    have hsub :
        S ⊆ (blockChainGraph G a b).closedNeighborSet ⟨i, v⟩ \
          (blockChainGraph G a b).closedNeighborSet ⟨j, u⟩ := by
      rintro _ ⟨z, ⟨hzv, hzB⟩, rfl⟩
      rw [Set.mem_sdiff, mem_closedNeighborSet, mem_closedNeighborSet,
        blockChainGraph_adj_mk_self]
      rw [mem_closedNeighborSet] at hzv
      refine ⟨hzv.imp (congrArg (Sigma.mk i)) id, ?_⟩
      rintro (heq | hadj)
      · exact hij (congrArg Sigma.fst heq)
      · rw [blockChainGraph_adj] at hadj
        rcases hadj with hsig | hbr
        · exact sigmaGraph_adj_of_fst_ne G (Ne.symm hij) hsig
        · exact hzB hbr
    calc
      w ≤ ((G i).closedNeighborSet v \ B).ncard := hsdiff_ge
      _ = S.ncard := (Set.ncard_image_of_injective _ sigma_mk_injective).symm
      _ ≤ ((blockChainGraph G a b).closedNeighborSet ⟨i, v⟩ \
            (blockChainGraph G a b).closedNeighborSet ⟨j, u⟩).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)

end BlockChain

/-! ### 2. Equitable `[M, 2 * M]` Block Partition and Block-to-Global Reduction -/

section BlockPartition

/-- Partition of `n` elements into `n / M` block sizes, assigning size `M` to the first
`n / M - 1` blocks and size `M + n % M` to the final block. -/
def blockSize (M n : ℕ) (i : Fin (n / M)) : ℕ :=
  if i.val + 1 < n / M then M else M + n % M

/-- Definitional expansion of `SimpleGraph.blockSize`. -/
theorem blockSize_def (M n : ℕ) (i : Fin (n / M)) :
    blockSize M n i = if i.val + 1 < n / M then M else M + n % M :=
  rfl

/-- Every block in `SimpleGraph.blockSize M n` has size at least `M`. -/
theorem le_blockSize (M n : ℕ) (i : Fin (n / M)) : M ≤ blockSize M n i := by
  rw [blockSize_def]
  split_ifs <;> omega

/-- For `1 ≤ M`, every block in `SimpleGraph.blockSize M n` has size at most `2 * M`. -/
theorem blockSize_le_two_mul {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (i : Fin (n / M)) :
    blockSize M n i ≤ 2 * M := by
  have hmod : n % M < M := Nat.mod_lt n (by omega)
  rw [blockSize_def]
  split_ifs <;> omega

/-- For `1 ≤ M` and `M ≤ n`, the `n / M` block sizes `SimpleGraph.blockSize M n i` sum to `n`. -/
theorem sum_blockSize {M n : ℕ} (hM : 1 ≤ M) (hn : M ≤ n) :
    ∑ i : Fin (n / M), blockSize M n i = n := by
  have hq : 1 ≤ n / M := Nat.div_pos hn hM
  let lastIdx : Fin (n / M) := ⟨n / M - 1, by omega⟩
  have hrewrite (i : Fin (n / M)) :
      blockSize M n i = M + if i = lastIdx then n % M else 0 := by
    rw [blockSize_def]
    by_cases hi : i = lastIdx
    · subst hi
      have hnotlt : ¬ (lastIdx.val + 1 < n / M) := by dsimp [lastIdx]; omega
      simp [hnotlt]
    · have hne : i.val ≠ n / M - 1 := fun hval ↦ hi (Fin.ext hval)
      have hlt : i.val + 1 < n / M := by omega
      simp [hi, hlt]
  simp_rw [hrewrite]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdiv := Nat.div_add_mod n M
  linarith [mul_comm (n / M) M]

/-- **Block-to-global bounded-degree reduction**: if for `2 ≤ M` every block size `m ∈ [M, 2 * M]`
admits a connected graph on `Fin m` with the `w`-strong neighborhood property and maximum degree
at most `B`, then every finite vertex type `V` with `M ≤ Fintype.card V` admits a connected graph
with the `w`-strong neighborhood property and maximum degree at most `B + 1`. -/
theorem exists_connected_hasStrongNeighborhood_of_block_bound
    {V : Type*} [Fintype V] {M w : ℕ} {B : ℝ}
    (hM : 2 ≤ M) (hn : M ≤ Fintype.card V)
    (hblock : ∀ ⦃m : ℕ⦄, M ≤ m → m ≤ 2 * M →
      ∃ H : SimpleGraph (Fin m), H.Connected ∧ HasStrongNeighborhood H w ∧
        ∀ [DecidableRel H.Adj], (H.maxDegree : ℝ) ≤ B) :
    ∃ G : SimpleGraph V, G.Connected ∧ HasStrongNeighborhood G w ∧
      ∀ [DecidableRel G.Adj], (G.maxDegree : ℝ) ≤ B + 1 := by
  have hM1 : 1 ≤ M := by omega
  let n : ℕ := Fintype.card V
  let T : ℕ := n / M
  have hT : 1 ≤ T := Nat.div_pos hn hM1
  let W : Fin T → Type := fun i ↦ Fin (blockSize M n i)
  have hexists (i : Fin T) :
      ∃ H : SimpleGraph (W i), H.Connected ∧ HasStrongNeighborhood H w ∧
        ∀ [DecidableRel H.Adj], (H.maxDegree : ℝ) ≤ B :=
    hblock (le_blockSize M n i) (blockSize_le_two_mul hM1 n i)
  choose H hH_conn hH_strong hH_deg using hexists
  let a : ∀ i : Fin T, W i := fun i ↦ ⟨0, by have := le_blockSize M n i; omega⟩
  let b : ∀ i : Fin T, W i := fun i ↦ ⟨1, by have := le_blockSize M n i; omega⟩
  have hab : ∀ i : Fin T, a i ≠ b i := fun i h ↦ by
    simpa [a, b] using congrArg Fin.val h
  let Gsig : SimpleGraph (Σ i : Fin T, W i) := blockChainGraph H a b
  have hconn_sig : Gsig.Connected := blockChainGraph_connected hT hH_conn
  have hstrong_sig : HasStrongNeighborhood Gsig w :=
    blockChainGraph_hasStrongNeighborhood hab hH_conn hH_strong
  have hdeg_sig : ∀ [DecidableRel Gsig.Adj], (Gsig.maxDegree : ℝ) ≤ B + 1 := by
    intro _
    exact maxDegree_blockChainGraph_le hT hab fun i ↦ hH_deg i
  have hcard : Fintype.card V = Fintype.card (Σ i : Fin T, W i) := by
    simp only [Fintype.card_sigma, W, Fintype.card_fin]
    exact (sum_blockSize hM1 hn).symm
  let e : V ≃ Σ i : Fin T, W i := Fintype.equivOfCardEq hcard
  let G : SimpleGraph V := Gsig.comap e
  let iso : G ≃g Gsig := ⟨e, Iff.rfl⟩
  refine ⟨G, iso.connected_iff.mpr hconn_sig, (Iso.hasStrongNeighborhood_iff iso w).mp hstrong_sig,
    ?_⟩
  intro _
  let _ : DecidableRel Gsig.Adj := Classical.decRel Gsig.Adj
  rw [iso.maxDegree_eq]
  exact hdeg_sig

end BlockPartition

end Papers.arxiv_2108_06733
