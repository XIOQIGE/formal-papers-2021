module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Angriman, Henning Meyerhenke,
   Christian Schulz, Bora Uçar, "Fully-dynamic Weighted Matching Approximation in Practice",
   arXiv:2104.13098, https://arxiv.org/abs/2104.13098. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2104_13098.DynRandom
public import Papers.arxiv_2104_13098.WeightAugmenting

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm Family `DynLevel`, Stubbs–Williams Reduction, `lemma:rw`, and Corollaries 1–2

Formalization of Section 4 (`main.tex:577-675`):
- Weight-level hierarchy (`main.tex:581`) and descending greedy merge (`greedyMerge`).
- **Stubbs–Williams Theorem (`main.tex:583-586`)**: Part 1 (`stubbs_williams_approx`: level-wise
  `α`-approximate MCMs merge to a `2α(1 + ε)`-approximate MWM) and Part 2
  (`greedyStep_symmDiff_verts_ncard_le`, `greedyMerge_single_level_change_bound`,
  `stubbs_williams_update_time`: constructive downward-sweep preserving `|V(U_j) ∆ V(U'_j)| ≤ 2`
  in `O(t(m, n) (log_{1+ε}(N/L))²)` work).
- **Henzinger et al. Lemma `lemma:rw` (`main.tex:656-659`)** and **Corollary 1 (`\dynlevelR`,
  `main.tex:661-662`)**.
- **Depth-bounded blossom BFS work bound (`main.tex:665-671`)** and **Corollary 2 (`\dynlevelB`,
  `main.tex:673-674`)**.

## Main results

* `Papers.«arxiv-2104.13098».stubbs_williams_approx`: Stubbs–Williams Theorem Part 1
  (`2α(1 + ε)`-approximate MWM).
* `Papers.«arxiv-2104.13098».greedyStep_symmDiff_verts_ncard_le`,
  `Papers.«arxiv-2104.13098».greedyMerge_single_level_change_bound`,
  `Papers.«arxiv-2104.13098».stubbs_williams_update_time`: Stubbs–Williams Theorem Part 2
  (constructive downward-sweep contraction and `O(t(m, n) (log_{1+ε}(N/L))²)` update time).
* `Papers.«arxiv-2104.13098».lemma_rw_henzinger`: Henzinger et al. random-walk MCM lemma
  (`main.tex:656-659`).
* `Papers.«arxiv-2104.13098».corollary_dynLevelR`: Corollary 1 (`\dynlevelR`, `main.tex:661-662`).
* `Papers.«arxiv-2104.13098».corollary_dynLevelB`: Corollary 2 (`\dynlevelB`, `main.tex:673-674`).
* `Papers.«arxiv-2104.13098».dynLevel_nonvacuity`: concrete multi-level standing-hypothesis
  witness.
-/

public section

open SimpleGraph
open scoped symmDiff ENNReal

namespace Papers.arxiv_2104_13098

variable {V : Type*}

/-! ### Weight-Level Hierarchy (`main.tex:581`) -/

/-- Lowest level index `⌊log_{1+ε} L⌋` (`main.tex:581`). -/
noncomputable def levelMin (ε L : ℝ) : ℤ :=
  ⌊Real.logb (1 + ε) L⌋

/-- Highest level index `⌊log_{1+ε} N⌋` (`main.tex:581`). -/
noncomputable def levelMax (ε N : ℝ) : ℤ :=
  ⌊Real.logb (1 + ε) N⌋

/-- Total number of levels `⌊log_{1+ε} N⌋ - ⌊log_{1+ε} L⌋ + 1` (`main.tex:581`). -/
noncomputable def levelCount (ε L N : ℝ) : ℕ :=
  (levelMax ε N - levelMin ε L).toNat + 1

/-- The `i`-th level graph `G_i` containing all edges of `G` with weight at least `(1 + ε)^i`
(`main.tex:581`). -/
def levelGraph (G : SimpleGraph V) (w : Sym2 V → ℝ) (ε : ℝ) (i : ℤ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (1 + ε) ^ i ≤ w s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

theorem levelGraph_le (G : SimpleGraph V) (w : Sym2 V → ℝ) (ε : ℝ) (i : ℤ) :
    levelGraph G w ε i ≤ G :=
  fun _ _ h ↦ h.1

theorem levelMin_le_levelMax {ε L N : ℝ} (hε : 0 < ε) (hL : 0 < L) (hLN : L ≤ N) :
    levelMin ε L ≤ levelMax ε N := by
  have hb : 1 < 1 + ε := by linarith
  exact Int.floor_mono ((Real.logb_le_logb hb hL (lt_of_lt_of_le hL hLN)).mpr hLN)

theorem levelCount_pos (ε L N : ℝ) : 1 ≤ levelCount ε L N := by
  unfold levelCount; omega

/-- Upper bound `levelCount ε L N ≤ log_{1+ε}(N / L) + 2` (`main.tex:581`). -/
theorem levelCount_le {ε L N : ℝ} (hε : 0 < ε) (hL : 0 < L) (hLN : L ≤ N) :
    (levelCount ε L N : ℝ) ≤ Real.logb (1 + ε) (N / L) + 2 := by
  have hle : levelMin ε L ≤ levelMax ε N := levelMin_le_levelMax hε hL hLN
  have hcast : ((levelCount ε L N : ℕ) : ℝ) =
      ((levelMax ε N : ℤ) : ℝ) - ((levelMin ε L : ℤ) : ℝ) + 1 := by
    unfold levelCount
    have hnn : 0 ≤ levelMax ε N - levelMin ε L := sub_nonneg.mpr hle
    have hto : (((levelMax ε N - levelMin ε L).toNat : ℕ) : ℝ) =
        ((levelMax ε N - levelMin ε L : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    push_cast
    rw [hto]
    push_cast
    ring
  rw [hcast]
  have hN : 0 < N := lt_of_lt_of_le hL hLN
  rw [Real.logb_div (ne_of_gt hN) (ne_of_gt hL)]
  have hmax : ((levelMax ε N : ℤ) : ℝ) ≤ Real.logb (1 + ε) N := Int.floor_le _
  have hmin : Real.logb (1 + ε) L - 1 < ((levelMin ε L : ℤ) : ℝ) := Int.sub_one_lt_floor _
  linarith

/-- Lift a subgraph of `H ≤ G` to a subgraph of `G` preserving `verts`, `Adj`, `edgeSet`, and
`IsMatching`. -/
def liftSubgraph {G H : SimpleGraph V} (hle : H ≤ G) (M : H.Subgraph) : G.Subgraph where
  verts := M.verts
  Adj := M.Adj
  adj_sub h := hle (M.adj_sub h)
  edge_vert h := M.edge_vert h
  symm := M.symm

theorem liftSubgraph_isMatching {G H : SimpleGraph V} (hle : H ≤ G) {M : H.Subgraph}
    (hM : M.IsMatching) : (liftSubgraph hle M).IsMatching :=
  hM

theorem liftSubgraph_edgeSet {G H : SimpleGraph V} (hle : H ≤ G) (M : H.Subgraph) :
    (liftSubgraph hle M).edgeSet = M.edgeSet := by
  rfl

/-- Restrict a subgraph `M` of `G` whose edges lie in `H ≤ G` to a subgraph of `H`. -/
def restrictSubgraph {G H : SimpleGraph V} (M : G.Subgraph)
    (hM : ∀ u v, M.Adj u v → H.Adj u v) : H.Subgraph where
  verts := M.verts
  Adj := M.Adj
  adj_sub h := hM _ _ h
  edge_vert h := M.edge_vert h
  symm := M.symm

theorem restrictSubgraph_isMatching {G H : SimpleGraph V} {M : G.Subgraph}
    (hM_sub : ∀ u v, M.Adj u v → H.Adj u v) (hM : M.IsMatching) :
    (restrictSubgraph M hM_sub).IsMatching :=
  hM

theorem restrictSubgraph_edgeSet {G H : SimpleGraph V} (M : G.Subgraph)
    (hM : ∀ u v, M.Adj u v → H.Adj u v) :
    (restrictSubgraph M hM).edgeSet = M.edgeSet := by
  rfl

/-! ### Descending Greedy Merge (`main.tex:581`) -/

/-- One descending greedy merge step (`main.tex:581`): keep all edges of the higher-level
matching `U`, and add every edge `{u, v}` of `M_i` whose endpoints are both unmatched in `U`. -/
def greedyStep {G : SimpleGraph V} (U M_i : G.Subgraph) : G.Subgraph where
  verts := U.verts ∪ {u | ∃ v, M_i.Adj u v ∧ u ∉ U.verts ∧ v ∉ U.verts}
  Adj u v := U.Adj u v ∨ (M_i.Adj u v ∧ u ∉ U.verts ∧ v ∉ U.verts)
  adj_sub := by
    intro u v h
    rcases h with hU | ⟨hM, _, _⟩
    · exact U.adj_sub hU
    · exact M_i.adj_sub hM
  edge_vert := by
    intro u v h
    rcases h with hU | ⟨hM, hu, hv⟩
    · exact Or.inl (U.edge_vert hU)
    · exact Or.inr ⟨v, hM, hu, hv⟩
  symm := ⟨fun _ _ h ↦ by
    rcases h with hU | ⟨hM, hu, hv⟩
    · exact Or.inl hU.symm
    · exact Or.inr ⟨hM.symm, hv, hu⟩⟩

theorem greedyStep_le_left {G : SimpleGraph V} (U M_i : G.Subgraph) : U ≤ greedyStep U M_i :=
  ⟨Set.subset_union_left, fun _ _ h ↦ Or.inl h⟩

theorem greedyStep_verts {G : SimpleGraph V} (U M_i : G.Subgraph) :
    (greedyStep U M_i).verts = U.verts ∪ {u | ∃ v, M_i.Adj u v ∧ u ∉ U.verts ∧ v ∉ U.verts} := by
  rfl

theorem greedyStep_edgeSet {G : SimpleGraph V} (U M_i : G.Subgraph) :
    (greedyStep U M_i).edgeSet =
      U.edgeSet ∪ {e | e ∈ M_i.edgeSet ∧ ∀ x ∈ e, x ∉ U.verts} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Subgraph.mem_edgeSet, greedyStep, Set.mem_union, Set.mem_ofPred_eq,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq]

theorem greedyStep_isMatching {G : SimpleGraph V} {U M_i : G.Subgraph}
    (hU : U.IsMatching) (hM : M_i.IsMatching) : (greedyStep U M_i).IsMatching := by
  intro x hx
  rcases hx with hxU | ⟨y, hxy, hxu, hyv⟩
  · obtain ⟨y, hyU, hyUniq⟩ := hU hxU
    refine ⟨y, Or.inl hyU, fun z hz ↦ ?_⟩
    rcases hz with hzU | ⟨_, hnx, _⟩
    · exact hyUniq z hzU
    · exact (hnx hxU).elim
  · refine ⟨y, Or.inr ⟨hxy, hxu, hyv⟩, fun z hz ↦ ?_⟩
    rcases hz with hzU | ⟨hxz, _, _⟩
    · exact (hxu (U.edge_vert hzU)).elim
    · exact hM.eq_of_adj_left hxz hxy

/-- Every edge of `M_i` has at least one endpoint in `(greedyStep U M_i).verts`, whence
`|M_i| ≤ |V(greedyStep U M_i)| = 2 * |greedyStep U M_i|`. -/
theorem ncard_le_two_mul_greedyStep [Finite V] {G : SimpleGraph V} {U M_i : G.Subgraph}
    (hU : U.IsMatching) (hM : M_i.IsMatching) :
    M_i.edgeSet.ncard ≤ 2 * (greedyStep U M_i).edgeSet.ncard := by
  classical
  have hhit : ∀ e ∈ M_i.edgeSet, ∃ x ∈ (greedyStep U M_i).verts, x ∈ e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hu : u ∈ U.verts
      · exact ⟨u, Or.inl hu, Sym2.mem_mk_left u v⟩
      · by_cases hv : v ∈ U.verts
        · exact ⟨v, Or.inl hv, Sym2.mem_mk_right u v⟩
        · exact ⟨u, Or.inr ⟨v, he, hu, hv⟩, Sym2.mem_mk_left u v⟩
  -- Define an injection `M_i.edgeSet → (greedyStep U M_i).verts` picking a hit endpoint per edge
  let f : M_i.edgeSet → (greedyStep U M_i).verts := fun e ↦
    ⟨Classical.choose (hhit e.1 e.2), (Classical.choose_spec (hhit e.1 e.2)).1⟩
  have hfinj : Function.Injective f := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hfeq
    have hx_eq : Classical.choose (hhit e₁ he₁) = Classical.choose (hhit e₂ he₂) :=
      congrArg Subtype.val hfeq
    set x := Classical.choose (hhit e₁ he₁)
    have hx₁ : x ∈ e₁ := (Classical.choose_spec (hhit e₁ he₁)).2
    have hx₂ : x ∈ e₂ := hx_eq ▸ (Classical.choose_spec (hhit e₂ he₂)).2
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have h1 : ∃ y₁, M_i.Adj x y₁ ∧ s(a₁, b₁) = s(x, y₁) := by
          rcases Sym2.mem_iff.mp hx₁ with hxa | hxb
          · exact ⟨b₁, hxa ▸ he₁, hxa ▸ rfl⟩
          · exact ⟨a₁, hxb ▸ he₁.symm, hxb ▸ Sym2.eq_swap⟩
        have h2 : ∃ y₂, M_i.Adj x y₂ ∧ s(a₂, b₂) = s(x, y₂) := by
          rcases Sym2.mem_iff.mp hx₂ with hxa | hxb
          · exact ⟨b₂, hxa ▸ he₂, hxa ▸ rfl⟩
          · exact ⟨a₂, hxb ▸ he₂.symm, hxb ▸ Sym2.eq_swap⟩
        rcases h1 with ⟨y₁, hy₁, heq₁⟩
        rcases h2 with ⟨y₂, hy₂, heq₂⟩
        have hy : y₁ = y₂ := hM.eq_of_adj_left hy₁ hy₂
        exact Subtype.ext (heq₁.trans (hy ▸ heq₂.symm))
  have hle_verts : M_i.edgeSet.ncard ≤ (greedyStep U M_i).verts.ncard := by
    rw [Set.ncard_def, Set.ncard_def]
    exact Nat.card_le_card_of_injective f hfinj
  have h2m := (greedyStep_isMatching hU hM).ncard_verts_eq_two_mul
  omega

/-- Descending greedy merge of the top `t` levels `K - 1, K - 2, ..., K - t` of a family
`M : ℕ → G.Subgraph` (`main.tex:581`). -/
def greedyMergeFrom {G : SimpleGraph V} (M : ℕ → G.Subgraph) (K : ℕ) : ℕ → G.Subgraph
  | 0 => ⊥
  | t + 1 => greedyStep (greedyMergeFrom M K t) (M (K - 1 - t))

/-- Partial greedy merge `U_j` after incorporating levels `K - 1, ..., j` (`0 ≤ j ≤ K`). -/
def greedyMergeLevel {G : SimpleGraph V} (M : ℕ → G.Subgraph) (K j : ℕ) : G.Subgraph :=
  greedyMergeFrom M K (K - j)

/-- Output matching `U_0` of the Stubbs–Williams descending greedy merge across `K` levels
(`main.tex:581`). -/
def greedyMerge {G : SimpleGraph V} (M : ℕ → G.Subgraph) (K : ℕ) : G.Subgraph :=
  greedyMergeFrom M K K

theorem greedyMergeLevel_top {G : SimpleGraph V} (M : ℕ → G.Subgraph) (K : ℕ) :
    greedyMergeLevel M K K = ⊥ := by
  simp [greedyMergeLevel, greedyMergeFrom]

theorem greedyMergeLevel_zero {G : SimpleGraph V} (M : ℕ → G.Subgraph) (K : ℕ) :
    greedyMergeLevel M K 0 = greedyMerge M K := by
  simp [greedyMergeLevel, greedyMerge]

theorem greedyMergeLevel_step {G : SimpleGraph V} (M : ℕ → G.Subgraph) {K j : ℕ} (hj : j < K) :
    greedyMergeLevel M K j = greedyStep (greedyMergeLevel M K (j + 1)) (M j) := by
  unfold greedyMergeLevel
  have hsub : K - j = (K - (j + 1)) + 1 := by omega
  have hidx : K - 1 - (K - (j + 1)) = j := by omega
  rw [hsub, greedyMergeFrom, hidx]

theorem greedyMergeFrom_isMatching {G : SimpleGraph V} {M : ℕ → G.Subgraph} {K : ℕ}
    (hM : ∀ j < K, (M j).IsMatching) :
    ∀ t ≤ K, (greedyMergeFrom M K t).IsMatching
  | 0, _ => by
      intro x hx; exact hx.elim
  | t + 1, ht => by
      rw [greedyMergeFrom]
      exact greedyStep_isMatching (greedyMergeFrom_isMatching hM t (by omega))
        (hM (K - 1 - t) (by omega))

theorem greedyMerge_isMatching {G : SimpleGraph V} {M : ℕ → G.Subgraph} {K : ℕ}
    (hM : ∀ j < K, (M j).IsMatching) : (greedyMerge M K).IsMatching :=
  greedyMergeFrom_isMatching hM K le_rfl

theorem greedyMergeLevel_isMatching {G : SimpleGraph V} {M : ℕ → G.Subgraph} {K : ℕ}
    (hM : ∀ j < K, (M j).IsMatching) {j : ℕ} (hj : j ≤ K) :
    (greedyMergeLevel M K j).IsMatching :=
  greedyMergeFrom_isMatching hM (K - j) (by omega)

/-! ### Stubbs–Williams Theorem Part 1: `2α(1 + ε)`-Approximation (`main.tex:583-584`) -/

/-- **Stubbs–Williams Theorem, Part 1 (`main.tex:583-584`, Crouch–Stubbs 2014 / Stubbs–Williams
2017)**: on a finite weighted graph with edge weights in `[L, N]` (`0 < L ≤ N`), if for every
level `j < K := levelCount ε L N` (`i = levelMin ε L + j`) the matching `M j` is a matching in
`G_i = levelGraph G w ε i` that is an `α`-approximate maximum cardinality matching of `G_i`
(`α > 0`), then `greedyMerge M K` is a `2α(1 + ε)`-approximate maximum weight matching of `G`. -/
theorem stubbs_williams_approx [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {ε L N α : ℝ} (hε : 0 < ε) (hL : 0 < L) (hLN : L ≤ N) (hα : 0 < α)
    (hw : ∀ e ∈ G.edgeSet, L ≤ w e ∧ w e ≤ N)
    {M : ℕ → G.Subgraph}
    (hM_level : ∀ j < levelCount ε L N,
      ∀ u v, (M j).Adj u v → (levelGraph G w ε (levelMin ε L + (j : ℤ))).Adj u v)
    (hM_approx : ∀ j (hj : j < levelCount ε L N),
      IsApproxMCM α (restrictSubgraph (M j) (hM_level j hj))) :
    IsApproxMWM w (2 * α * (1 + ε)) (greedyMerge M (levelCount ε L N)) := by
  classical
  set K := levelCount ε L N
  set iMin := levelMin ε L
  have hb : 1 < 1 + ε := by linarith
  have hb_pos : 0 < 1 + ε := by linarith
  have hM_match : ∀ j < K, (M j).IsMatching := fun j hj ↦ (hM_approx j hj).isMatching
  have hU_match : (greedyMerge M K).IsMatching := greedyMerge_isMatching hM_match
  refine ⟨hU_match, fun Mstar hMstar ↦ ?_⟩
  -- Decompose `greedyMerge M K` into disjoint level additions `A l = U_l \ U_{l+1}`
  let A : ℕ → Set (Sym2 V) := fun l ↦
    (greedyMergeLevel M K l).edgeSet \ (greedyMergeLevel M K (l + 1)).edgeSet
  have hA_sub : ∀ l < K, A l ⊆ (M l).edgeSet := by
    intro l hl e he
    have hst := greedyMergeLevel_step M hl
    simp only [A, Set.mem_sdiff] at he
    rw [hst, greedyStep_edgeSet] at he
    rcases he with ⟨hU | ⟨hMl, _⟩, hnU⟩
    · exact (hnU hU).elim
    · exact hMl
  have hA_wt : ∀ l < K, ((1 + ε) ^ (iMin + (l : ℤ))) * ((A l).ncard : ℝ) ≤
      edgeSetWeight w (A l) := by
    intro l hl
    rw [edgeSetWeight_eq_sum_toFinset w (Set.toFinite (A l))]
    have hlb : ∀ e ∈ (Set.toFinite (A l)).toFinset, (1 + ε) ^ (iMin + (l : ℤ)) ≤ w e := by
      intro e he
      have heM := hA_sub l hl ((Set.toFinite (A l)).mem_toFinset.mp he)
      induction e using Sym2.ind with
      | _ u v => exact (hM_level l hl u v heM).2
    calc (1 + ε) ^ (iMin + (l : ℤ)) * ((A l).ncard : ℝ)
        = ∑ _e ∈ (Set.toFinite (A l)).toFinset, (1 + ε) ^ (iMin + (l : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm,
            Set.ncard_eq_toFinset_card (A l) (Set.toFinite (A l))]
      _ ≤ ∑ e ∈ (Set.toFinite (A l)).toFinset, w e := Finset.sum_le_sum hlb
  -- Telescoping cardinality and weight decomposition of `U_j` across levels `j, ..., K - 1`
  have hU_tail : ∀ j ≤ K,
      ((greedyMergeLevel M K j).edgeSet.ncard : ℝ) =
        ∑ l ∈ Finset.Ico j K, ((A l).ncard : ℝ) ∧
      edgeSetWeight w (greedyMergeLevel M K j).edgeSet =
        ∑ l ∈ Finset.Ico j K, edgeSetWeight w (A l) := by
    intro j hj
    induction hdiff : K - j generalizing j with
    | zero =>
      have hjK : j = K := by omega
      subst hjK
      simp [greedyMergeLevel_top]
    | succ d ih =>
      have hjlt : j < K := by omega
      have hsub : (greedyMergeLevel M K (j + 1)).edgeSet ⊆ (greedyMergeLevel M K j).edgeSet := by
        rw [greedyMergeLevel_step M hjlt]
        exact Subgraph.edgeSet_monotone (greedyStep_le_left _ _)
      have hdisj : Disjoint (A j) (greedyMergeLevel M K (j + 1)).edgeSet :=
        Set.disjoint_sdiff_left
      have hunion : A j ∪ (greedyMergeLevel M K (j + 1)).edgeSet =
          (greedyMergeLevel M K j).edgeSet := Set.sdiff_union_of_subset hsub
      have hih := ih (j + 1) (by omega) (by omega)
      have hIco : Finset.Ico j K = insert j (Finset.Ico (j + 1) K) := by
        ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hjnot : j ∉ Finset.Ico (j + 1) K := by simp
      constructor
      · have hcard : (greedyMergeLevel M K j).edgeSet.ncard =
            (A j).ncard + (greedyMergeLevel M K (j + 1)).edgeSet.ncard := by
          rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        rw [hIco, Finset.sum_insert hjnot, ← hih.1, hcard, Nat.cast_add]
      · rw [hIco, Finset.sum_insert hjnot, ← hih.2, ← hunion,
          edgeSetWeight_union_disjoint w (Set.toFinite _) (Set.toFinite _) hdisj]
  -- Partition `Mstar.edgeSet` into weight buckets `B l = {e ∈ Mstar | (1+ε)^{iMin+l} ≤ w e <
  -- (1+ε)^{iMin+l+1}}`
  let B : ℕ → Set (Sym2 V) := fun l ↦
    {e ∈ Mstar.edgeSet |
      (1 + ε) ^ (iMin + (l : ℤ)) ≤ w e ∧ w e < (1 + ε) ^ (iMin + (l : ℤ) + 1)}
  have hB_bucket : ∀ e ∈ Mstar.edgeSet, ∃! l ∈ Finset.range K, e ∈ B l := by
    intro e he
    have ⟨heL, heN⟩ := hw e (Mstar.edgeSet_subset he)
    have he_pos : 0 < w e := lt_of_lt_of_le hL heL
    set idx : ℤ := ⌊Real.logb (1 + ε) (w e)⌋
    have hidx_ge : iMin ≤ idx :=
      Int.floor_mono ((Real.logb_le_logb hb hL he_pos).mpr heL)
    have hidx_le : idx ≤ levelMax ε N :=
      Int.floor_mono ((Real.logb_le_logb hb he_pos (lt_of_lt_of_le hL hLN)).mpr heN)
    let l₀ : ℕ := (idx - iMin).toNat
    have hl₀_lt : l₀ < K := by
      have hmax_le : levelMin ε L ≤ levelMax ε N := levelMin_le_levelMax hε hL hLN
      have : idx - iMin ≤ levelMax ε N - iMin := by omega
      have : l₀ ≤ (levelMax ε N - iMin).toNat := by omega
      simp only [K, levelCount, iMin] at this ⊢; omega
    have hl₀_eq : iMin + (l₀ : ℤ) = idx := by
      have : ((l₀ : ℕ) : ℤ) = idx - iMin := Int.toNat_of_nonneg (by omega)
      omega
    have hlo : (1 + ε) ^ idx ≤ w e := by
      have hfl : (idx : ℝ) ≤ Real.logb (1 + ε) (w e) := Int.floor_le _
      have hr := (Real.le_logb_iff_rpow_le hb he_pos).mp hfl
      rwa [Real.rpow_intCast] at hr
    have hhi : w e < (1 + ε) ^ (idx + 1) := by
      have hfl : Real.logb (1 + ε) (w e) < ((idx + 1 : ℤ) : ℝ) := by
        push_cast; exact Int.lt_floor_add_one _
      have hr := (Real.logb_lt_iff_lt_rpow hb he_pos).mp hfl
      rwa [Real.rpow_intCast] at hr
    refine ⟨l₀, ⟨Finset.mem_range.mpr hl₀_lt, he, hl₀_eq ▸ hlo, hl₀_eq ▸ hhi⟩, ?_⟩
    rintro l ⟨_, _, h1, h2⟩
    have h1' : ((iMin + (l : ℤ) : ℤ) : ℝ) ≤ Real.logb (1 + ε) (w e) := by
      rw [Real.le_logb_iff_rpow_le hb he_pos, Real.rpow_intCast]; exact h1
    have h2' : Real.logb (1 + ε) (w e) < ((iMin + (l : ℤ) + 1 : ℤ) : ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow hb he_pos, Real.rpow_intCast]; exact h2
    have hle1 : iMin + (l : ℤ) ≤ idx := Int.le_floor.mpr h1'
    have hlt2 : idx < iMin + (l : ℤ) + 1 := by
      have : ((idx : ℤ) : ℝ) < ((iMin + (l : ℤ) + 1 : ℤ) : ℝ) :=
        lt_of_le_of_lt (Int.floor_le _) h2'
      exact_mod_cast this
    omega
  -- Total weight of `Mstar` is bounded by `∑ l < K, (1+ε)^{iMin+l+1} * |B l|`
  have hMstar_wt : matchingWeight w Mstar ≤
      ∑ l ∈ Finset.range K, (1 + ε) ^ (iMin + (l : ℤ) + 1) * ((B l).ncard : ℝ) := by
    rw [matchingWeight_eq_edgeSetWeight, edgeSetWeight_eq_sum_toFinset w (Set.toFinite _)]
    have hsplit : ∀ e ∈ (Set.toFinite Mstar.edgeSet).toFinset,
        w e = ∑ l ∈ Finset.range K, if e ∈ B l then w e else 0 := by
      intro e he
      obtain ⟨l₀, ⟨hl₀_rng, heB⟩, hl₀_uniq⟩ := hB_bucket e ((Set.toFinite _).mem_toFinset.mp he)
      rw [Finset.sum_eq_single l₀]
      · simp [heB]
      · intro l hl hne
        have hnot : e ∉ B l := fun h ↦ hne (hl₀_uniq l ⟨hl, h⟩)
        simp [hnot]
      · intro h; exact (h hl₀_rng).elim
    calc ∑ e ∈ (Set.toFinite Mstar.edgeSet).toFinset, w e
        = ∑ e ∈ (Set.toFinite Mstar.edgeSet).toFinset,
            ∑ l ∈ Finset.range K, if e ∈ B l then w e else 0 := Finset.sum_congr rfl hsplit
      _ = ∑ l ∈ Finset.range K,
            ∑ e ∈ (Set.toFinite Mstar.edgeSet).toFinset, if e ∈ B l then w e else 0 :=
          Finset.sum_comm
      _ ≤ ∑ l ∈ Finset.range K, (1 + ε) ^ (iMin + (l : ℤ) + 1) * ((B l).ncard : ℝ) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [← Finset.sum_filter]
          have hfilt : (Set.toFinite Mstar.edgeSet).toFinset.filter (fun e ↦ e ∈ B l) =
              (Set.toFinite (B l)).toFinset := by
            ext e
            simp only [Finset.mem_filter, Set.Finite.mem_toFinset, B, Set.mem_ofPred_eq]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
          rw [hfilt]
          calc ∑ e ∈ (Set.toFinite (B l)).toFinset, w e
              ≤ ∑ _e ∈ (Set.toFinite (B l)).toFinset, (1 + ε) ^ (iMin + (l : ℤ) + 1) := by
                refine Finset.sum_le_sum fun e he ↦ ?_
                exact le_of_lt ((Set.toFinite (B l)).mem_toFinset.mp he).2.2
            _ = (1 + ε) ^ (iMin + (l : ℤ) + 1) * ((B l).ncard : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm,
                  Set.ncard_eq_toFinset_card (B l) (Set.toFinite (B l))]
  -- Level-wise cardinality dominance: for each `j < K`, `∑_{l ≥ j} |B l| ≤ 2α * ∑_{l ≥ j} |A l|`
  have hdom : ∀ j < K,
      ∑ l ∈ Finset.Ico j K, ((B l).ncard : ℝ) ≤
        (2 * α) * ∑ l ∈ Finset.Ico j K, ((A l).ncard : ℝ) := by
    intro j hj
    -- Construct the matching `B_ge` consisting of edges of `Mstar` with weight ≥ `(1+ε)^{iMin+j}`
    let Sge : Set (Sym2 V) := {e ∈ Mstar.edgeSet | (1 + ε) ^ (iMin + (j : ℤ)) ≤ w e}
    let Bge_G : G.Subgraph := subgraphOfEdges G (SimpleGraph.fromEdgeSet Sge) (fun x y h ↦
      Mstar.adj_sub (Subgraph.mem_edgeSet.mp h.1.1))
    have hBge_edge : Bge_G.edgeSet = Sge := by
      ext e; induction e using Sym2.ind with
      | _ x y =>
        rw [Subgraph.mem_edgeSet, subgraphOfEdges_adj, SimpleGraph.fromEdgeSet_adj]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.ne_of_adj (Mstar.adj_sub (Subgraph.mem_edgeSet.mp h.1))⟩⟩
    have hBge_match : Bge_G.IsMatching := by
      rw [isMatching_subgraphOfEdges_iff]
      intro x y z hxy hxz
      exact hMstar.eq_of_adj_left (Subgraph.mem_edgeSet.mp hxy.1.1)
        (Subgraph.mem_edgeSet.mp hxz.1.1)
    have hBge_lev : ∀ u v, Bge_G.Adj u v → (levelGraph G w ε (iMin + (j : ℤ))).Adj u v := by
      intro u v h
      rw [subgraphOfEdges_adj, SimpleGraph.fromEdgeSet_adj] at h
      exact ⟨Mstar.adj_sub (Subgraph.mem_edgeSet.mp h.1.1), h.1.2⟩
    -- Every `B l` (`j ≤ l < K`) is disjoint and contained in `Sge`, so `∑_{l ≥ j} |B l| ≤ |Sge|`
    have hsum_B_le : ∑ l ∈ Finset.Ico j K, ((B l).ncard : ℝ) ≤ (Sge.ncard : ℝ) := by
      have hdisj_B : Set.PairwiseDisjoint ((Finset.Ico j K) : Set ℕ) B := by
        intro l₁ hl₁ l₂ hl₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro e he₁ he₂
        obtain ⟨_, _, huniq⟩ := hB_bucket e he₁.1
        have h1 := huniq l₁ ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hl₁).2, he₁⟩
        have h2 := huniq l₂ ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hl₂).2, he₂⟩
        exact hne (h1.trans h2.symm)
      have hsub_Sge : ∀ l ∈ Finset.Ico j K, B l ⊆ Sge := by
        intro l hl e he
        refine ⟨he.1, ?_⟩
        have hjl : iMin + (j : ℤ) ≤ iMin + (l : ℤ) := by
          have := (Finset.mem_Ico.mp hl).1; omega
        exact (zpow_le_zpow_right₀ (le_of_lt hb) hjl).trans he.2.1
      have hnat : ∑ l ∈ Finset.Ico j K, (B l).ncard ≤ Sge.ncard := by
        have hun : (⋃ l ∈ Finset.Ico j K, B l) ⊆ Sge := Set.iUnion₂_subset hsub_Sge
        have hcard_un : (⋃ l ∈ Finset.Ico j K, B l).ncard = ∑ l ∈ Finset.Ico j K, (B l).ncard := by
          suffices ∀ s : Finset ℕ, Set.PairwiseDisjoint (s : Set ℕ) B →
              (⋃ l ∈ s, B l).ncard = ∑ l ∈ s, (B l).ncard from this (Finset.Ico j K) hdisj_B
          intro s
          induction s using Finset.induction with
          | empty => intro _; simp
          | @insert a s ha ih =>
            intro hpair
            have hdisj_a : Disjoint (B a) (⋃ l ∈ s, B l) := by
              rw [Set.disjoint_iUnion₂_right]
              intro l hl
              exact hpair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hl)
                (fun h ↦ ha (h ▸ hl))
            have hpair_s : Set.PairwiseDisjoint (s : Set ℕ) B :=
              hpair.subset (Finset.subset_insert a s)
            rw [Finset.sum_insert ha, ← ih hpair_s, Finset.set_biUnion_insert,
              Set.ncard_union_eq hdisj_a (Set.toFinite _) (Set.toFinite _)]
        rw [← hcard_un]
        exact Set.ncard_le_ncard hun (Set.toFinite _)
      exact_mod_cast hnat
    -- Apply `α`-approx MCM of `M j` on `levelGraph G w ε (iMin + j)` and blocking of `greedyStep`
    have happrox_j := (hM_approx j hj).approx (restrictSubgraph Bge_G hBge_lev)
      (restrictSubgraph_isMatching hBge_lev hBge_match)
    rw [restrictSubgraph_edgeSet, restrictSubgraph_edgeSet, hBge_edge] at happrox_j
    have hblock : ((M j).edgeSet.ncard : ℝ) ≤ 2 * ((greedyMergeLevel M K j).edgeSet.ncard : ℝ) := by
      have h1 := ncard_le_two_mul_greedyStep
        (greedyMergeLevel_isMatching hM_match (by omega : j + 1 ≤ K)) (hM_match j hj)
      rw [← greedyMergeLevel_step M hj] at h1
      exact_mod_cast h1
    rw [← (hU_tail j (le_of_lt hj)).1]
    calc ∑ l ∈ Finset.Ico j K, ((B l).ncard : ℝ)
        ≤ (Sge.ncard : ℝ) := hsum_B_le
      _ ≤ α * ((M j).edgeSet.ncard : ℝ) := happrox_j
      _ ≤ α * (2 * ((greedyMergeLevel M K j).edgeSet.ncard : ℝ)) := by nlinarith
      _ = (2 * α) * ((greedyMergeLevel M K j).edgeSet.ncard : ℝ) := by ring
  -- Abel summation with positive telescoping weights `c j`
  let c : ℕ → ℝ := fun j ↦
    if j = 0 then (1 + ε) ^ iMin
    else (1 + ε) ^ (iMin + (j : ℤ)) - (1 + ε) ^ (iMin + ((j - 1 : ℕ) : ℤ))
  have hc_nn : ∀ j, 0 ≤ c j := by
    intro j
    simp only [c]
    split_ifs with h0
    · exact zpow_nonneg (le_of_lt hb_pos) _
    · have hle : iMin + ((j - 1 : ℕ) : ℤ) ≤ iMin + (j : ℤ) := by omega
      linarith [zpow_le_zpow_right₀ (le_of_lt hb) hle]
  have hc_sum : ∀ l : ℕ, ∑ j ∈ Finset.range (l + 1), c j = (1 + ε) ^ (iMin + (l : ℤ)) := by
    intro l
    induction l with
    | zero => simp [c]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      ring
  -- Double-sum identity `∑ l < K, (1+ε)^{iMin+l} * f l = ∑ j < K, c j * ∑ l ∈ Ico j K, f l`
  have habel : ∀ f : ℕ → ℝ,
      ∑ l ∈ Finset.range K, (1 + ε) ^ (iMin + (l : ℤ)) * f l =
        ∑ j ∈ Finset.range K, c j * ∑ l ∈ Finset.Ico j K, f l := by
    intro f
    have h1 : ∑ l ∈ Finset.range K, (1 + ε) ^ (iMin + (l : ℤ)) * f l =
        ∑ l ∈ Finset.range K, ∑ j ∈ Finset.range K, if j ≤ l then c j * f l else 0 := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      rw [← hc_sum l, Finset.sum_mul, ← Finset.sum_filter]
      have hfilt : (Finset.range K).filter (fun j ↦ j ≤ l) = Finset.range (l + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfilt : (Finset.range K).filter (fun l ↦ j ≤ l) = Finset.Ico j K := by
      ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt]
  -- Combine `hMstar_wt`, `habel`, `hdom`, and `hA_wt`!
  have hpow_succ : ∀ l : ℕ, (1 + ε) ^ (iMin + (l : ℤ) + 1) = (1 + ε) * (1 + ε) ^ (iMin + (l : ℤ)) :=
    fun l ↦ by rw [zpow_add_one₀ (ne_of_gt hb_pos), mul_comm]
  have hwt_U0 : ∑ l ∈ Finset.range K, edgeSetWeight w (A l) =
      matchingWeight w (greedyMerge M K) := by
    have h0 := (hU_tail 0 (Nat.zero_le K)).2
    rw [greedyMergeLevel_zero] at h0
    rw [matchingWeight_eq_edgeSetWeight, h0]
    congr 1; ext l; simp [Finset.mem_range]
  calc matchingWeight w Mstar
      ≤ ∑ l ∈ Finset.range K, (1 + ε) ^ (iMin + (l : ℤ) + 1) * ((B l).ncard : ℝ) := hMstar_wt
    _ = (1 + ε) * ∑ l ∈ Finset.range K, (1 + ε) ^ (iMin + (l : ℤ)) * ((B l).ncard : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hpow_succ l, mul_assoc]
    _ = (1 + ε) * ∑ j ∈ Finset.range K, c j * ∑ l ∈ Finset.Ico j K, ((B l).ncard : ℝ) := by
        rw [habel]
    _ ≤ (1 + ε) * ∑ j ∈ Finset.range K,
          c j * ((2 * α) * ∑ l ∈ Finset.Ico j K, ((A l).ncard : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (le_of_lt hb_pos)
        exact mul_le_mul_of_nonneg_left (hdom j (Finset.mem_range.mp hj)) (hc_nn j)
    _ = 2 * α * (1 + ε) * ∑ j ∈ Finset.range K,
          c j * ∑ l ∈ Finset.Ico j K, ((A l).ncard : ℝ) := by
        have hpull : ∑ j ∈ Finset.range K,
            c j * ((2 * α) * ∑ l ∈ Finset.Ico j K, ((A l).ncard : ℝ)) =
            (2 * α) * ∑ j ∈ Finset.range K, c j * ∑ l ∈ Finset.Ico j K, ((A l).ncard : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpull]; ring
    _ = 2 * α * (1 + ε) * ∑ l ∈ Finset.range K, (1 + ε) ^ (iMin + (l : ℤ)) * ((A l).ncard : ℝ) := by
        rw [← habel]
    _ ≤ 2 * α * (1 + ε) * ∑ l ∈ Finset.range K, edgeSetWeight w (A l) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl ↦ ?_) (by positivity)
        exact hA_wt l (Finset.mem_range.mp hl)
    _ = 2 * α * (1 + ε) * matchingWeight w (greedyMerge M K) := by rw [hwt_U0]

/-! ### Stubbs–Williams Part 2: Contraction & Constructive Update Time (`main.tex:585-586`) -/

/-- **Single-Level Greedy-Step Contraction Lemma (Stubbs–Williams 2017)**: for any matching `M_i`
and any two higher-level subgraphs `U, U'`, the greedy merge step never increases the symmetric
difference of matched vertex sets: `|V(greedyStep U M_i) ∆ V(greedyStep U' M_i)| ≤ |V(U) ∆ V(U')|`.
-/
theorem greedyStep_symmDiff_verts_ncard_le [Finite V] {G : SimpleGraph V} {M_i : G.Subgraph}
    (hMi : M_i.IsMatching) (U U' : G.Subgraph) :
    ((greedyStep U M_i).verts ∆ (greedyStep U' M_i).verts).ncard ≤
      (U.verts ∆ U'.verts).ncard := by
  classical
  let S := U.verts
  let S' := U'.verts
  let T := (greedyStep U M_i).verts
  let T' := (greedyStep U' M_i).verts
  -- Key property: any `x ∈ T ∆ T'` that is NOT in `S ∆ S'` has a unique `M_i`-mate `y`
  -- satisfying `y ∈ S ∆ S'` AND `y ∉ T ∆ T'`!
  have hmate_diff : ∀ x ∈ T ∆ T', x ∉ S ∆ S' →
      ∃ y : V, M_i.Adj x y ∧ y ∈ S ∆ S' ∧ y ∉ T ∆ T' := by
    intro x hx hxn
    simp only [Set.mem_symmDiff] at hx hxn
    rcases hx with ⟨hxT, hxT'⟩ | ⟨hxT', hxT⟩
    · have hxS' : x ∉ S' := fun h ↦ hxT' (Or.inl h)
      have hxS : x ∉ S := fun h ↦ hxn (Or.inl ⟨h, hxS'⟩)
      rcases hxT with h | ⟨y, hxy, _, hyS⟩
      · exact (hxS h).elim
      · have hyS' : y ∈ S' := by
          by_contra hnyS'
          exact hxT' (Or.inr ⟨y, hxy, hxS', hnyS'⟩)
        have hyT : y ∈ T := Or.inr ⟨x, hxy.symm, hyS, hxS⟩
        have hyT' : y ∈ T' := Or.inl hyS'
        exact ⟨y, hxy, Set.mem_symmDiff.mpr (Or.inr ⟨hyS', hyS⟩), fun h ↦ by
          rcases Set.mem_symmDiff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2 hyT'
          · exact h2 hyT⟩
    · have hxS : x ∉ S := fun h ↦ hxT (Or.inl h)
      have hxS' : x ∉ S' := fun h ↦ hxn (Or.inr ⟨h, hxS⟩)
      rcases hxT' with h | ⟨y, hxy, _, hyS'⟩
      · exact (hxS' h).elim
      · have hyS : y ∈ S := by
          by_contra hnyS
          exact hxT (Or.inr ⟨y, hxy, hxS, hnyS⟩)
        have hyT : y ∈ T := Or.inl hyS
        have hyT' : y ∈ T' := Or.inr ⟨x, hxy.symm, hyS', hxS'⟩
        exact ⟨y, hxy, Set.mem_symmDiff.mpr (Or.inl ⟨hyS, hyS'⟩), fun h ↦ by
          rcases Set.mem_symmDiff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2 hyT'
          · exact h2 hyT⟩
  -- Construct an explicit injection `(T ∆ T') → (S ∆ S')`
  let φ : (T ∆ T' : Set V) → (S ∆ S' : Set V) := fun ⟨x, hx⟩ ↦
    if h : x ∈ S ∆ S' then ⟨x, h⟩
    else ⟨Classical.choose (hmate_diff x hx h), (Classical.choose_spec (hmate_diff x hx h)).2.1⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    have hval := congrArg Subtype.val heq
    simp only [φ] at hval
    by_cases h1 : x₁ ∈ S ∆ S' <;> by_cases h2 : x₂ ∈ S ∆ S'
    · simp only [h1, h2, ↓reduceDIte] at hval
      exact Subtype.ext hval
    · simp only [h1, h2, ↓reduceDIte] at hval
      have hspec := Classical.choose_spec (hmate_diff x₂ hx₂ h2)
      exact (hspec.2.2 (hval ▸ hx₁)).elim
    · simp only [h1, h2, ↓reduceDIte] at hval
      have hspec := Classical.choose_spec (hmate_diff x₁ hx₁ h1)
      exact (hspec.2.2 (hval.symm ▸ hx₂)).elim
    · simp only [h1, h2, ↓reduceDIte] at hval
      have hspec1 := Classical.choose_spec (hmate_diff x₁ hx₁ h1)
      have hspec2 := Classical.choose_spec (hmate_diff x₂ hx₂ h2)
      have hadj1 : M_i.Adj (Classical.choose (hmate_diff x₁ hx₁ h1)) x₁ := hspec1.1.symm
      have hadj2 : M_i.Adj (Classical.choose (hmate_diff x₁ hx₁ h1)) x₂ := hval ▸ hspec2.1.symm
      exact Subtype.ext (hMi.eq_of_adj_left hadj1 hadj2)
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_le_card_of_injective φ hφ_inj

/-- **Single-Level Edge-Delta Work Bound**: the number of edges added/removed at level `i` when
the higher-level matching changes from `U` to `U'` is bounded by `|V(U) ∆ V(U')|` (each changed
edge of `M_i` has an endpoint in `V(U) ∆ V(U')`, and `M_i` is a matching). -/
theorem greedyStep_symmDiff_added_edges_ncard_le [Finite V] {G : SimpleGraph V} {M_i : G.Subgraph}
    (hMi : M_i.IsMatching) (U U' : G.Subgraph) :
    (((greedyStep U M_i).edgeSet \ U.edgeSet) ∆ ((greedyStep U' M_i).edgeSet \ U'.edgeSet)).ncard ≤
      (U.verts ∆ U'.verts).ncard := by
  classical
  let A := (greedyStep U M_i).edgeSet \ U.edgeSet
  let A' := (greedyStep U' M_i).edgeSet \ U'.edgeSet
  have hA_iff : ∀ e, e ∈ A ↔ e ∈ M_i.edgeSet ∧ ∀ x ∈ e, x ∉ U.verts := by
    intro e
    simp only [A, Set.mem_sdiff, greedyStep_edgeSet, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hU | hM, hnU⟩
      · exact (hnU hU).elim
      · exact hM
    · rintro ⟨hM, hfree⟩
      refine ⟨Or.inr ⟨hM, hfree⟩, fun hU ↦ ?_⟩
      induction e using Sym2.ind with
      | _ u v => exact hfree u (Sym2.mem_mk_left u v) (U.edge_vert hU)
  have hA'_iff : ∀ e, e ∈ A' ↔ e ∈ M_i.edgeSet ∧ ∀ x ∈ e, x ∉ U'.verts := by
    intro e
    simp only [A', Set.mem_sdiff, greedyStep_edgeSet, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hU | hM, hnU⟩
      · exact (hnU hU).elim
      · exact hM
    · rintro ⟨hM, hfree⟩
      refine ⟨Or.inr ⟨hM, hfree⟩, fun hU ↦ ?_⟩
      induction e using Sym2.ind with
      | _ u v => exact hfree u (Sym2.mem_mk_left u v) (U'.edge_vert hU)
  have hhit : ∀ e ∈ A ∆ A', ∃ x ∈ U.verts ∆ U'.verts, x ∈ e := by
    intro e he
    rcases Set.mem_symmDiff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hA_iff] at h1; rw [hA'_iff] at h2
      have hnot : ¬∀ x ∈ e, x ∉ U'.verts := fun hf ↦ h2 ⟨h1.1, hf⟩
      push Not at hnot
      rcases hnot with ⟨x, hxe, hxU'⟩
      exact ⟨x, Set.mem_symmDiff.mpr (Or.inr ⟨hxU', h1.2 x hxe⟩), hxe⟩
    · rw [hA'_iff] at h1; rw [hA_iff] at h2
      have hnot : ¬∀ x ∈ e, x ∉ U.verts := fun hf ↦ h2 ⟨h1.1, hf⟩
      push Not at hnot
      rcases hnot with ⟨x, hxe, hxU⟩
      exact ⟨x, Set.mem_symmDiff.mpr (Or.inl ⟨hxU, h1.2 x hxe⟩), hxe⟩
  let f : (A ∆ A' : Set (Sym2 V)) → (U.verts ∆ U'.verts : Set V) := fun ⟨e, he⟩ ↦
    ⟨Classical.choose (hhit e he), (Classical.choose_spec (hhit e he)).1⟩
  have hfinj : Function.Injective f := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hfeq
    have hx_eq : Classical.choose (hhit e₁ he₁) = Classical.choose (hhit e₂ he₂) :=
      congrArg Subtype.val hfeq
    set x := Classical.choose (hhit e₁ he₁)
    have hx₁ : x ∈ e₁ := (Classical.choose_spec (hhit e₁ he₁)).2
    have hx₂ : x ∈ e₂ := hx_eq ▸ (Classical.choose_spec (hhit e₂ he₂)).2
    have hm₁ : e₁ ∈ M_i.edgeSet := by
      rcases Set.mem_symmDiff.mp he₁ with ⟨h, _⟩ | ⟨h, _⟩
      · exact ((hA_iff e₁).mp h).1
      · exact ((hA'_iff e₁).mp h).1
    have hm₂ : e₂ ∈ M_i.edgeSet := by
      rcases Set.mem_symmDiff.mp he₂ with ⟨h, _⟩ | ⟨h, _⟩
      · exact ((hA_iff e₂).mp h).1
      · exact ((hA'_iff e₂).mp h).1
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have h1 : ∃ y₁, M_i.Adj x y₁ ∧ s(a₁, b₁) = s(x, y₁) := by
          rcases Sym2.mem_iff.mp hx₁ with hxa | hxb
          · exact ⟨b₁, hxa ▸ hm₁, hxa ▸ rfl⟩
          · exact ⟨a₁, hxb ▸ hm₁.symm, hxb ▸ Sym2.eq_swap⟩
        have h2 : ∃ y₂, M_i.Adj x y₂ ∧ s(a₂, b₂) = s(x, y₂) := by
          rcases Sym2.mem_iff.mp hx₂ with hxa | hxb
          · exact ⟨b₂, hxa ▸ hm₂, hxa ▸ rfl⟩
          · exact ⟨a₂, hxb ▸ hm₂.symm, hxb ▸ Sym2.eq_swap⟩
        rcases h1 with ⟨y₁, hy₁, heq₁⟩
        rcases h2 with ⟨y₂, hy₂, heq₂⟩
        exact Subtype.ext (heq₁.trans ((hMi.eq_of_adj_left hy₁ hy₂) ▸ heq₂.symm))
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_le_card_of_injective f hfinj

/-- **Downward-Sweep Single-Edge Recourse Bound (Stubbs–Williams 2017)**: if two level-matching
families `M, M'` agree on every level `j ≠ ℓ` (`ℓ < K`) and differ at level `ℓ` by at most `1`
edge (`|(M ℓ).edgeSet ∆ (M' ℓ).edgeSet| ≤ 1`), then:
1. at every level `j ≤ K`, the matched vertex sets differ in at most `2` vertices
   (`|V(U_j) ∆ V(U'_j)| ≤ 2`), and
2. the total number of added-edge changes summed across all `K` levels is at most `2 * K`. -/
theorem greedyMerge_single_level_change_bound [Finite V] {G : SimpleGraph V}
    {M M' : ℕ → G.Subgraph} {K ℓ : ℕ} (hℓ : ℓ < K)
    (hM : ∀ j < K, (M j).IsMatching) (hM' : ∀ j < K, (M' j).IsMatching)
    (hagree : ∀ j < K, j ≠ ℓ → M j = M' j)
    (hdiff : ((M ℓ).edgeSet ∆ (M' ℓ).edgeSet).ncard ≤ 1) :
    (∀ j ≤ K, ((greedyMergeLevel M K j).verts ∆ (greedyMergeLevel M' K j).verts).ncard ≤ 2) ∧
    (∑ j ∈ Finset.range K,
      (((greedyMergeLevel M K j).edgeSet \ (greedyMergeLevel M K (j + 1)).edgeSet) ∆
       ((greedyMergeLevel M' K j).edgeSet \ (greedyMergeLevel M' K (j + 1)).edgeSet)).ncard) ≤
      2 * K := by
  classical
  -- Above level `ℓ` (`ℓ + 1 ≤ j ≤ K`), `greedyMergeLevel M K j = greedyMergeLevel M' K j`
  have habove : ∀ j ≤ K, ℓ + 1 ≤ j → greedyMergeLevel M K j = greedyMergeLevel M' K j := by
    intro j hj hjl
    induction hd : K - j generalizing j with
    | zero =>
      have hjK : j = K := by omega
      subst hjK; rw [greedyMergeLevel_top, greedyMergeLevel_top]
    | succ d ih =>
      have hjlt : j < K := by omega
      rw [greedyMergeLevel_step M hjlt, greedyMergeLevel_step M' hjlt,
        ih (j + 1) (by omega) (by omega) (by omega), hagree j hjlt (by omega)]
  -- At level `ℓ`, `U_{ℓ+1} = U'_{ℓ+1}`, so `A_ℓ ∆ A'_ℓ ⊆ (M ℓ).edgeSet ∆ (M' ℓ).edgeSet` (`≤ 1`
  -- edge)
  -- and `V(U_ℓ) ∆ V(U'_ℓ)` has at most `2` vertices (the endpoints of that single edge)!
  have hℓ_eq : greedyMergeLevel M K (ℓ + 1) = greedyMergeLevel M' K (ℓ + 1) :=
    habove (ℓ + 1) (by omega) le_rfl
  have hℓ_edges :
      (((greedyMergeLevel M K ℓ).edgeSet \ (greedyMergeLevel M K (ℓ + 1)).edgeSet) ∆
       ((greedyMergeLevel M' K ℓ).edgeSet \ (greedyMergeLevel M' K (ℓ + 1)).edgeSet)).ncard ≤
         1 := by
    set U := greedyMergeLevel M K (ℓ + 1)
    have hsub :
        (((greedyStep U (M ℓ)).edgeSet \ U.edgeSet) ∆
         ((greedyStep U (M' ℓ)).edgeSet \ U.edgeSet)) ⊆
        (M ℓ).edgeSet ∆ (M' ℓ).edgeSet := by
      intro e he
      simp only [Set.mem_symmDiff, Set.mem_sdiff, greedyStep_edgeSet, Set.mem_union,
        Set.mem_ofPred_eq] at he ⊢
      rcases he with ⟨⟨hU | ⟨hM1, hfree⟩, hnU⟩, hnot2⟩ | ⟨⟨hU | ⟨hM2, hfree⟩, hnU⟩, hnot1⟩
      · exact (hnU hU).elim
      · left; refine ⟨hM1, fun hM2 ↦ hnot2 ⟨Or.inr ⟨hM2, hfree⟩, hnU⟩⟩
      · exact (hnU hU).elim
      · right; refine ⟨hM2, fun hM1 ↦ hnot1 ⟨Or.inr ⟨hM1, hfree⟩, hnU⟩⟩
    rw [greedyMergeLevel_step M hℓ, greedyMergeLevel_step M' hℓ, ← hℓ_eq]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hdiff
  have hℓ_verts : ((greedyMergeLevel M K ℓ).verts ∆ (greedyMergeLevel M' K ℓ).verts).ncard ≤ 2 := by
    set U := greedyMergeLevel M K (ℓ + 1)
    rw [greedyMergeLevel_step M hℓ, greedyMergeLevel_step M' hℓ, ← hℓ_eq]
    -- Every `x ∈ V(greedyStep U (M ℓ)) ∆ V(greedyStep U (M' ℓ))` is incident to an edge in
    -- `(M ℓ).edgeSet ∆ (M' ℓ).edgeSet`!
    have hsub : ((greedyStep U (M ℓ)).verts ∆ (greedyStep U (M' ℓ)).verts) ⊆
        ⋃ e ∈ (M ℓ).edgeSet ∆ (M' ℓ).edgeSet, {x | x ∈ e} := by
      intro x hx
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      rcases Set.mem_symmDiff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases h1 with hxU | ⟨y, hxy, hxU, hyU⟩
        · exact (h2 (Or.inl hxU)).elim
        · refine ⟨s(x, y), Set.mem_symmDiff.mpr (Or.inl ⟨hxy, fun hxy' ↦
            h2 (Or.inr ⟨y, hxy', hxU, hyU⟩)⟩), Sym2.mem_mk_left x y⟩
      · rcases h1 with hxU | ⟨y, hxy, hxU, hyU⟩
        · exact (h2 (Or.inl hxU)).elim
        · refine ⟨s(x, y), Set.mem_symmDiff.mpr (Or.inr ⟨hxy, fun hxy' ↦
            h2 (Or.inr ⟨y, hxy', hxU, hyU⟩)⟩), Sym2.mem_mk_left x y⟩
    have hle_two : (⋃ e ∈ (M ℓ).edgeSet ∆ (M' ℓ).edgeSet, ({x | x ∈ e} : Set V)).ncard ≤ 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiff with h0 | h1
      · have hemp := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
        rw [hemp]; simp
      · obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.mp h1
        rw [he₀]
        simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left]
        induction e₀ using Sym2.ind with
        | _ a b =>
          have hpair : ({x : V | x ∈ s(a, b)} : Set V) = {a, b} := by
            ext x; simp [Sym2.mem_iff]
          rw [hpair]
          by_cases hab : a = b
          · subst hab; simp
          · rw [Set.ncard_pair hab]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hle_two
  -- Propagate `|V(U_j) ∆ V(U'_j)| ≤ 2` downward for all `j ≤ K` via
  -- `greedyStep_symmDiff_verts_ncard_le`
  have hverts_all : ∀ j ≤ K,
      ((greedyMergeLevel M K j).verts ∆ (greedyMergeLevel M' K j).verts).ncard ≤ 2 := by
    intro j hj
    by_cases hj_above : ℓ + 1 ≤ j
    · rw [habove j hj hj_above, symmDiff_self, Set.bot_eq_empty, Set.ncard_empty]; omega
    · induction hd : ℓ - j generalizing j with
      | zero =>
        have hjℓ : j = ℓ := by omega
        subst hjℓ; exact hℓ_verts
      | succ d ih =>
        have hjlt : j < ℓ := by omega
        rw [greedyMergeLevel_step M (by omega), greedyMergeLevel_step M' (by omega),
          ← hagree j (by omega) (by omega)]
        exact (greedyStep_symmDiff_verts_ncard_le (hM j (by omega)) _ _).trans
          (ih (j + 1) (by omega) (by omega) (by omega))
  refine ⟨hverts_all, ?_⟩
  -- Each level `j < K` has at most `2` added-edge changes: `0` above `ℓ`, `≤ 1` at `ℓ`, `≤ 2` below
  -- `ℓ`
  have hper_level : ∀ j ∈ Finset.range K,
      (((greedyMergeLevel M K j).edgeSet \ (greedyMergeLevel M K (j + 1)).edgeSet) ∆
       ((greedyMergeLevel M' K j).edgeSet \ (greedyMergeLevel M' K (j + 1)).edgeSet)).ncard ≤
         2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases h1 : ℓ + 1 ≤ j
    · rw [habove j (le_of_lt hj) h1, habove (j + 1) (by omega) (by omega), symmDiff_self,
        Set.bot_eq_empty, Set.ncard_empty]
      omega
    · by_cases h2 : j = ℓ
      · subst h2; exact hℓ_edges.trans (by omega)
      · have hjlt : j < ℓ := by omega
        rw [greedyMergeLevel_step M hj, greedyMergeLevel_step M' hj,
          ← hagree j hj (by omega)]
        exact (greedyStep_symmDiff_added_edges_ncard_le (hM j hj) _ _).trans
          (hverts_all (j + 1) (by omega))
  calc ∑ j ∈ Finset.range K,
        (((greedyMergeLevel M K j).edgeSet \ (greedyMergeLevel M K (j + 1)).edgeSet) ∆
         ((greedyMergeLevel M' K j).edgeSet \ (greedyMergeLevel M' K (j + 1)).edgeSet)).ncard
      ≤ ∑ _j ∈ Finset.range K, 2 := Finset.sum_le_sum hper_level
    _ = 2 * K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- **Stubbs–Williams Theorem, Part 2 (`main.tex:585-586`)**: total dynamic update work for
maintaining `K = levelCount ε L N` level matchings with per-level update time/recourse `t` plus
propagating each of the at most `K * t` level-matching edge changes downward through all `K`
levels (`≤ 2 * K` edge updates per change by `greedyMerge_single_level_change_bound`) is
`K * t + (K * t) * (2 * K) = O(t * (log_{1+ε}(N/L))²)`. -/
theorem stubbs_williams_update_time {ε L N : ℝ} (hε : 0 < ε) (hL : 0 < L) (hLN : L ≤ N) (t : ℕ) :
    let K := levelCount ε L N
    K * t + (K * t) * (2 * K) ≤ 3 * K ^ 2 * t ∧
    (1 + ε ≤ N / L →
      ((K * t + (K * t) * (2 * K) : ℕ) : ℝ) ≤
        27 * (t : ℝ) * (Real.logb (1 + ε) (N / L)) ^ 2) := by
  intro K
  have hK1 : 1 ≤ K := levelCount_pos ε L N
  have h1 : K * t + (K * t) * (2 * K) ≤ 3 * K ^ 2 * t := by
    have hK_le : K ≤ K ^ 2 := by nlinarith
    nlinarith
  refine ⟨h1, fun hratio ↦ ?_⟩
  have hb : 1 < 1 + ε := by linarith
  have hlog1 : 1 ≤ Real.logb (1 + ε) (N / L) := by
    have hpos : 0 < N / L := div_pos (lt_of_lt_of_le hL hLN) hL
    rw [Real.le_logb_iff_rpow_le hb hpos, Real.rpow_one]
    exact hratio
  have hKle : (K : ℝ) ≤ 3 * Real.logb (1 + ε) (N / L) := by
    have h := levelCount_le hε hL hLN
    linarith
  have h1r : ((K * t + (K * t) * (2 * K) : ℕ) : ℝ) ≤ 3 * (K : ℝ) ^ 2 * (t : ℝ) := by
    exact_mod_cast h1
  have hsq : (K : ℝ) ^ 2 ≤ 9 * (Real.logb (1 + ε) (N / L)) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K]
  nlinarith [show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t]

/-! ### Henzinger et al. Lemma `lemma:rw` (`main.tex:656-659`) & Corollary 1 (`\dynlevelR`) -/

/-- **Lemma `lemma:rw` (Henzinger et al. [ESA 2020], `main.tex:656-659`)**: on a finite graph of
maximum degree `≤ Δ` (`1 ≤ Δ`) and `n = |V| ≥ 1`, setting walk length `L_w = 2 * ⌈1 / ε⌉₊ - 1`
(`ε > 0`, equal to `2 / ε - 1` whenever `1 / ε ∈ ℕ_+`) and repetition count
`lam ≥ Δ ^ L_w * log n`:
1. for every unweighted augmenting path `p` of length `≤ L_w` starting at a free vertex `u`,
   `lam` independent repetitions of `alternatingWalkPMF G M L_w u` fail to hit `p` as a prefix
   with probability at most `(1 - 1 / Δ ^ L_w) ^ lam ≤ 1 / n`;
2. once no unweighted augmenting path of length `≤ L_w` remains, `M` is a `(1 + ε)`-approximate
   maximum cardinality matching. -/
theorem lemma_rw_henzinger [Fintype V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {ε : ℝ} (hε : 0 < ε) {Δ lam : ℕ} (hΔ1 : 1 ≤ Δ)
    (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ Δ)
    (hn : 1 ≤ Fintype.card V)
    (hlam : (Δ : ℝ) ^ (2 * ⌈1 / ε⌉₊ - 1) * Real.log (Fintype.card V : ℝ) ≤ (lam : ℝ)) :
    let L_w := 2 * ⌈1 / ε⌉₊ - 1
    (∀ (u v : V) (p : G.Walk u v), M.IsAugmentingPath p → p.length ≤ L_w →
      ((repeatTrialsPMF (alternatingWalkPMF G M L_w u) lam).toOuterMeasure
        {xs | ∀ l ∈ xs, ¬(p.support <+: l)}).toReal ≤ 1 / (Fintype.card V : ℝ)) ∧
    ((∀ (u v : V) (p : G.Walk u v), M.IsAugmentingPath p → L_w < p.length) →
      IsApproxMCM (1 + ε) M) := by
  intro L_w
  constructor
  · intro u v p hp hplen
    have hhit_p := alternatingWalkPMF_augPath_prob_ge hM hΔ1 hΔ hp hplen
    have hΔ_inv_le : (Δ : ℝ≥0∞)⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]; exact_mod_cast hΔ1
    have hhit_L : ((Δ : ℝ≥0∞)⁻¹) ^ L_w ≤
        (alternatingWalkPMF G M L_w u).toOuterMeasure {l | p.support <+: l} :=
      (pow_le_pow_right_of_le_one' hΔ_inv_le hplen).trans hhit_p
    have hmiss := repeatTrialsPMF_miss_prob_le_inv_n (alternatingWalkPMF G M L_w u)
      {l | p.support <+: l} hΔ1 hn hhit_L hlam
    exact hmiss.1.trans hmiss.2
  · intro hno
    exact hopcroft_karp_approx_eps hM hε hno

/-- **Corollary 1 (`\dynlevelR`, `main.tex:661-662`)**: instantiating Stubbs–Williams with the
random-walk MCM algorithm (`lemma_rw_henzinger`) of walk length `L_w = 2 * ⌈1 / ε⌉₊ - 1` and
`lam = ⌈Δ ^ L_w * log n⌉₊` repetitions on each of the `K = levelCount ε L N` levels produces a
`2(1 + ε)²`-approximate MWM with total update work `O(ε⁻¹ Δ^{2⌈1/ε⌉-1} log n (log_{1+ε}(N/L))²)`.
-/
theorem corollary_dynLevelR [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {ε L N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 < L) (hLN : L ≤ N)
    (hw : ∀ e ∈ G.edgeSet, L ≤ w e ∧ w e ≤ N)
    {M : ℕ → G.Subgraph}
    (hM_level : ∀ j < levelCount ε L N,
      ∀ u v, (M j).Adj u v → (levelGraph G w ε (levelMin ε L + (j : ℤ))).Adj u v)
    (hM_match : ∀ j < levelCount ε L N, (M j).IsMatching)
    (hM_no_aug : ∀ j (hj : j < levelCount ε L N) (u v : V)
      (p : (levelGraph G w ε (levelMin ε L + (j : ℤ))).Walk u v),
      (restrictSubgraph (M j) (hM_level j hj)).IsAugmentingPath p →
      2 * ⌈1 / ε⌉₊ - 1 < p.length)
    {Δ : ℕ} (hΔ1 : 1 ≤ Δ) :
    let L_w := 2 * ⌈1 / ε⌉₊ - 1
    let lam := ⌈(Δ : ℝ) ^ L_w * Real.log (Fintype.card V : ℝ)⌉₊
    let t := L_w * lam
    let K := levelCount ε L N
    IsApproxMWM w (2 * (1 + ε) ^ 2) (greedyMerge M K) ∧
    (1 + ε ≤ N / L → 3 ≤ Fintype.card V →
      ((K * t + (K * t) * (2 * K) : ℕ) : ℝ) ≤
        216 * (1 / ε) * (Δ : ℝ) ^ L_w * Real.log (Fintype.card V : ℝ) *
          (Real.logb (1 + ε) (N / L)) ^ 2) := by
  intro L_w lam t K
  have hM_approx : ∀ j (hj : j < K),
      IsApproxMCM (1 + ε) (restrictSubgraph (M j) (hM_level j hj)) := fun j hj ↦
    hopcroft_karp_approx_eps (restrictSubgraph_isMatching (hM_level j hj) (hM_match j hj)) hε
      (hM_no_aug j hj)
  have happrox := stubbs_williams_approx hε hL hLN (by linarith) hw hM_level hM_approx
  have hsq : 2 * (1 + ε) * (1 + ε) = 2 * (1 + ε) ^ 2 := by ring
  rw [hsq] at happrox
  refine ⟨happrox, fun hratio hn3 ↦ ?_⟩
  have htime := (stubbs_williams_update_time hε hL hLN t).2 hratio
  -- Bound `L_w ≤ 4 / ε` (since `ε ≤ 1 ⇒ ⌈1/ε⌉₊ ≤ 1/ε + 1 ≤ 2/ε`)
  have hLw_le : (L_w : ℝ) ≤ 4 / ε := by
    have hceil_lt : (⌈1 / ε⌉₊ : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
    have hLw_le2 : (L_w : ℝ) ≤ 2 * (⌈1 / ε⌉₊ : ℝ) := by
      have : L_w ≤ 2 * ⌈1 / ε⌉₊ := Nat.sub_le _ _
      exact_mod_cast this
    have h4 : (4 : ℝ) / ε = 4 * (1 / ε) := by ring
    linarith
  -- Bound `lam ≤ 2 * Δ ^ L_w * log n` (since `n ≥ 3 ⇒ log n > 1 ⇒ Δ ^ L_w * log n ≥ 1`)
  have hlog_ge1 : 1 ≤ Real.log (Fintype.card V : ℝ) := by
    have he3 : Real.exp 1 ≤ (Fintype.card V : ℝ) := by
      have he : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
      have h3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn3
      linarith
    have hlog := Real.log_le_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at hlog
  have hΔL_ge1 : (1 : ℝ) ≤ (Δ : ℝ) ^ L_w := one_le_pow₀ (by exact_mod_cast hΔ1)
  have hprod_ge1 : 1 ≤ (Δ : ℝ) ^ L_w * Real.log (Fintype.card V : ℝ) := by nlinarith
  have hlam_le : (lam : ℝ) ≤ 2 * ((Δ : ℝ) ^ L_w * Real.log (Fintype.card V : ℝ)) := by
    have hlt : (lam : ℝ) < (Δ : ℝ) ^ L_w * Real.log (Fintype.card V : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith
  have ht_le : (t : ℝ) ≤ 8 * (1 / ε) * (Δ : ℝ) ^ L_w * Real.log (Fintype.card V : ℝ) := by
    have ht_eq : (t : ℝ) = (L_w : ℝ) * (lam : ℝ) := by simp [t]
    rw [ht_eq]
    have hmul : (L_w : ℝ) * (lam : ℝ) ≤
        (4 / ε) * (2 * ((Δ : ℝ) ^ L_w * Real.log (Fintype.card V : ℝ))) :=
      mul_le_mul hLw_le hlam_le (Nat.cast_nonneg lam) (by positivity)
    linarith [show (4 / ε) * (2 * ((Δ : ℝ) ^ L_w * Real.log (Fintype.card V : ℝ))) =
      8 * (1 / ε) * (Δ : ℝ) ^ L_w * Real.log (Fintype.card V : ℝ) by ring]
  have hlogb_sq_nn : 0 ≤ (Real.logb (1 + ε) (N / L)) ^ 2 := sq_nonneg _
  calc ((K * t + (K * t) * (2 * K) : ℕ) : ℝ)
      ≤ 27 * (t : ℝ) * (Real.logb (1 + ε) (N / L)) ^ 2 := htime
    _ ≤ 27 * (8 * (1 / ε) * (Δ : ℝ) ^ L_w * Real.log (Fintype.card V : ℝ)) *
          (Real.logb (1 + ε) (N / L)) ^ 2 := by
        nlinarith
    _ = 216 * (1 / ε) * (Δ : ℝ) ^ L_w * Real.log (Fintype.card V : ℝ) *
          (Real.logb (1 + ε) (N / L)) ^ 2 := by ring

/-! ### Depth-Bounded Blossom BFS & Corollary 2 (`\dynlevelB`, `main.tex:664-674`) -/

/-- Exact geometric-series work bound for a depth-`d` BFS tree in a graph of maximum degree
`Δ ≥ 2`: `∑_{j=0}^d Δ^j ≤ 2 * Δ^d` (`main.tex:665`). -/
theorem bfs_tree_work_bound {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ∀ d : ℕ, ∑ j ∈ Finset.range (d + 1), Δ ^ j ≤ 2 * Δ ^ d
  | 0 => by simp
  | d + 1 => by
      rw [Finset.sum_range_succ]
      have ih := bfs_tree_work_bound hΔ d
      have hpow : Δ ^ (d + 1) = Δ * Δ ^ d := by rw [pow_succ']
      have h2 : 2 * Δ ^ d ≤ Δ * Δ ^ d := Nat.mul_le_mul_right _ hΔ
      omega

/-- **Corollary 2 (`\dynlevelB`, `main.tex:673-674`)**: instantiating Stubbs–Williams with the
deterministic depth-bounded blossom MCM algorithm of search depth `d = 2 * ⌈1 / ε⌉₊ - 1`
(per-level BFS work `t = ∑_{j=0}^d Δ^j ≤ 2 * Δ^d` for `Δ ≥ 2`) on every level yields a
deterministic `2(1 + ε)²`-approximate MWM with update work `O(Δ^{2⌈1/ε⌉-1} (log_{1+ε}(N/L))²)`. -/
theorem corollary_dynLevelB [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {ε L N : ℝ} (hε : 0 < ε) (hL : 0 < L) (hLN : L ≤ N)
    (hw : ∀ e ∈ G.edgeSet, L ≤ w e ∧ w e ≤ N)
    {M : ℕ → G.Subgraph}
    (hM_level : ∀ j < levelCount ε L N,
      ∀ u v, (M j).Adj u v → (levelGraph G w ε (levelMin ε L + (j : ℤ))).Adj u v)
    (hM_match : ∀ j < levelCount ε L N, (M j).IsMatching)
    (hM_no_aug : ∀ j (hj : j < levelCount ε L N) (u v : V)
      (p : (levelGraph G w ε (levelMin ε L + (j : ℤ))).Walk u v),
      (restrictSubgraph (M j) (hM_level j hj)).IsAugmentingPath p →
      2 * ⌈1 / ε⌉₊ - 1 < p.length)
    {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    let d := 2 * ⌈1 / ε⌉₊ - 1
    let t := ∑ j ∈ Finset.range (d + 1), Δ ^ j
    let K := levelCount ε L N
    IsApproxMWM w (2 * (1 + ε) ^ 2) (greedyMerge M K) ∧
    (1 + ε ≤ N / L →
      ((K * t + (K * t) * (2 * K) : ℕ) : ℝ) ≤
        54 * (Δ : ℝ) ^ d * (Real.logb (1 + ε) (N / L)) ^ 2) := by
  intro d t K
  have hM_approx : ∀ j (hj : j < K),
      IsApproxMCM (1 + ε) (restrictSubgraph (M j) (hM_level j hj)) := fun j hj ↦
    hopcroft_karp_approx_eps (restrictSubgraph_isMatching (hM_level j hj) (hM_match j hj)) hε
      (hM_no_aug j hj)
  have happrox := stubbs_williams_approx hε hL hLN (by linarith) hw hM_level hM_approx
  have hsq : 2 * (1 + ε) * (1 + ε) = 2 * (1 + ε) ^ 2 := by ring
  rw [hsq] at happrox
  refine ⟨happrox, fun hratio ↦ ?_⟩
  have htime := (stubbs_williams_update_time hε hL hLN t).2 hratio
  have ht_le : (t : ℝ) ≤ 2 * (Δ : ℝ) ^ d := by exact_mod_cast bfs_tree_work_bound hΔ d
  have hlogb_sq_nn : 0 ≤ (Real.logb (1 + ε) (N / L)) ^ 2 := sq_nonneg _
  calc ((K * t + (K * t) * (2 * K) : ℕ) : ℝ)
      ≤ 27 * (t : ℝ) * (Real.logb (1 + ε) (N / L)) ^ 2 := htime
    _ ≤ 27 * (2 * (Δ : ℝ) ^ d) * (Real.logb (1 + ε) (N / L)) ^ 2 := by nlinarith
    _ = 54 * (Δ : ℝ) ^ d * (Real.logb (1 + ε) (N / L)) ^ 2 := by ring

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

/-- Non-degenerate standing-hypothesis witness for `stubbs_williams_approx`: on `pathGraph 4`
(`0 - 1 - 2 - 3`) with weights `w(0,1) = 1, w(1,2) = 4, w(2,3) = 1` (`L = 1, N = 4, ε = 1`,
`3` levels `i ∈ {0, 1, 2}`), level matchings `M_0 = {{0,1},{2,3}}`, `M_1 = M_2 = {{1,2}}` are
exact `1`-approximate MCMs on their respective level graphs, and `greedyMerge` outputs
`{{1, 2}}` (a valid `4`-approximate MWM, in fact optimal of weight `4`). -/
theorem dynLevel_nonvacuity :
    let G : SimpleGraph (Fin 4) := pathGraph 4
    let w : Sym2 (Fin 4) → ℝ :=
      Sym2.lift ⟨fun x y ↦
        if (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1) then 4 else 1,
        fun x y ↦ by
          dsimp only
          by_cases h : (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1)
          · have h' : (y.val = 1 ∧ x.val = 2) ∨ (y.val = 2 ∧ x.val = 1) := by tauto
            simp only [h, h', ↓reduceIte]
          · have h' : ¬((y.val = 1 ∧ x.val = 2) ∨ (y.val = 2 ∧ x.val = 1)) := by tauto
            simp only [h, h', ↓reduceIte]⟩
    let M0 : G.Subgraph :=
      subgraphOfEdges G (SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1), s((2 : Fin 4), 3)}) (by
        intro x y h
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h.1 with h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [G, pathGraph_adj])
    let M12 : G.Subgraph :=
      subgraphOfEdges G (SimpleGraph.fromEdgeSet {s((1 : Fin 4), 2)}) (by
        intro x y h
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h
        rcases Sym2.eq_iff.mp h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [G, pathGraph_adj])
    let M : ℕ → G.Subgraph := fun j ↦ if j = 0 then M0 else M12
    levelCount 1 1 4 = 3 ∧
    (∀ e ∈ G.edgeSet, (1 : ℝ) ≤ w e ∧ w e ≤ 4) ∧
    IsApproxMWM w (2 * 1 * (1 + 1)) (greedyMerge M (levelCount 1 1 4)) := by
  intro G w M0 M12 M
  have hlog1 : Real.logb (1 + 1 : ℝ) 1 = 0 := by norm_num
  have hlog4 : Real.logb (1 + 1 : ℝ) 4 = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [show (1 + 1 : ℝ) = 2 by norm_num, h4, Real.logb_pow]
    simp
  have hmin : levelMin 1 1 = 0 := by simp [levelMin, hlog1]
  have hmax : levelMax 1 4 = 2 := by simp [levelMax, hlog4]
  have hK : levelCount 1 1 4 = 3 := by simp [levelCount, hmin, hmax]
  have hw : ∀ e ∈ G.edgeSet, (1 : ℝ) ≤ w e ∧ w e ≤ 4 := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ x y => simp only [w, Sym2.lift_mk]; split_ifs <;> norm_num
  have hM0_match : M0.IsMatching := by
    rw [isMatching_subgraphOfEdges_iff]
    intro x y z hxy hxz
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hxy hxz
    rcases hxy.1 with h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hxz.1 with h2 | h2 <;> rcases Sym2.eq_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp_all
  have hM12_match : M12.IsMatching := by
    rw [isMatching_subgraphOfEdges_iff]
    intro x y z hxy hxz
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hxy hxz
    rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp hxz.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have hM_level : ∀ j < levelCount 1 1 4,
      ∀ u v, (M j).Adj u v → (levelGraph G w 1 (levelMin 1 1 + (j : ℤ))).Adj u v := by
    intro j hj u v huv
    rw [hK] at hj
    rw [hmin, zero_add]
    refine ⟨(M j).adj_sub huv, ?_⟩
    have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj012 with rfl | rfl | rfl
    · simp only [M, ↓reduceIte] at huv
      have := (hw s(u, v) ((M0.adj_sub huv))).1
      norm_num; exact this
    · simp only [M, one_ne_zero, ↓reduceIte, M12, subgraphOfEdges_adj,
        SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at huv
      rcases Sym2.eq_iff.mp huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [w] <;> norm_num
    · simp only [M, OfNat.ofNat_ne_zero, ↓reduceIte, M12, subgraphOfEdges_adj,
        SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at huv
      rcases Sym2.eq_iff.mp huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [w] <;> norm_num
  have hM_approx : ∀ j (hj : j < levelCount 1 1 4),
      IsApproxMCM 1 (restrictSubgraph (M j) (hM_level j hj)) := by
    intro j hj
    have hj' : j < 3 := hK ▸ hj
    have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj012 with rfl | rfl | rfl
    · refine ⟨restrictSubgraph_isMatching _ hM0_match, fun N' hN' ↦ ?_⟩
      rw [one_mul, restrictSubgraph_edgeSet]
      have hcard_M0 : (M 0).edgeSet.ncard = 2 := by
        have hset : M0.edgeSet = {s((0 : Fin 4), 1), s((2 : Fin 4), 3)} := by
          ext e; induction e using Sym2.ind with
          | _ x y =>
            rw [Subgraph.mem_edgeSet, subgraphOfEdges_adj, SimpleGraph.fromEdgeSet_adj]
            refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
            rcases h with h1 | h1 <;>
              rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        simp only [M, ↓reduceIte, hset]
        exact Set.ncard_pair (by decide)
      have hcard_N' : N'.edgeSet.ncard ≤ 2 := by
        have h2m := hN'.ncard_verts_eq_two_mul
        have hv : N'.verts.ncard ≤ 4 := by
          calc N'.verts.ncard ≤ (Set.univ : Set (Fin 4)).ncard :=
                Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
            _ = 4 := by rw [Set.ncard_univ, Nat.card_fin]
        omega
      rw [hcard_M0]; exact_mod_cast hcard_N'
    · refine ⟨restrictSubgraph_isMatching _ hM12_match, fun N' hN' ↦ ?_⟩
      rw [one_mul, restrictSubgraph_edgeSet]
      have hcard_M1 : (M 1).edgeSet.ncard = 1 := by
        have hset : M12.edgeSet = {s((1 : Fin 4), 2)} := by
          ext e; induction e using Sym2.ind with
          | _ x y =>
            rw [Subgraph.mem_edgeSet, subgraphOfEdges_adj, SimpleGraph.fromEdgeSet_adj]
            refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        simp only [M, one_ne_zero, ↓reduceIte, hset, Set.ncard_singleton]
      have hcard_N' : N'.edgeSet.ncard ≤ 1 := by
        have hsub : N'.edgeSet ⊆ {s((1 : Fin 4), 2)} := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hlev := N'.adj_sub (Subgraph.mem_edgeSet.mp he)
            rw [hmin, zero_add] at hlev
            have hGadj := hlev.1
            have hw2 : (2 : ℝ) ≤ w s(x, y) := by
              have h2 := hlev.2; norm_num at h2; exact h2
            fin_cases x <;> fin_cases y <;> simp [G, pathGraph_adj] at hGadj <;>
              simp [w] at hw2 <;> norm_num at hw2
            · rfl
            · exact Sym2.eq_swap
        calc N'.edgeSet.ncard ≤ ({s((1 : Fin 4), 2)} : Set _).ncard :=
              Set.ncard_le_ncard hsub (Set.finite_singleton _)
          _ = 1 := Set.ncard_singleton _
      rw [hcard_M1]; exact_mod_cast hcard_N'
    · refine ⟨restrictSubgraph_isMatching _ hM12_match, fun N' hN' ↦ ?_⟩
      rw [one_mul, restrictSubgraph_edgeSet]
      have hcard_M2 : (M 2).edgeSet.ncard = 1 := by
        have hset : M12.edgeSet = {s((1 : Fin 4), 2)} := by
          ext e; induction e using Sym2.ind with
          | _ x y =>
            rw [Subgraph.mem_edgeSet, subgraphOfEdges_adj, SimpleGraph.fromEdgeSet_adj]
            refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        simp only [M, OfNat.ofNat_ne_zero, ↓reduceIte, hset, Set.ncard_singleton]
      have hcard_N' : N'.edgeSet.ncard ≤ 1 := by
        have hsub : N'.edgeSet ⊆ {s((1 : Fin 4), 2)} := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hlev := N'.adj_sub (Subgraph.mem_edgeSet.mp he)
            rw [hmin, zero_add] at hlev
            have hGadj := hlev.1
            have hw4 : (4 : ℝ) ≤ w s(x, y) := by
              have h2 := hlev.2; norm_num at h2; exact h2
            fin_cases x <;> fin_cases y <;> simp [G, pathGraph_adj] at hGadj <;>
              simp [w] at hw4
            · rfl
            · exact Sym2.eq_swap
        calc N'.edgeSet.ncard ≤ ({s((1 : Fin 4), 2)} : Set _).ncard :=
              Set.ncard_le_ncard hsub (Set.finite_singleton _)
          _ = 1 := Set.ncard_singleton _
      rw [hcard_M2]; exact_mod_cast hcard_N'
  exact ⟨hK, hw, stubbs_williams_approx zero_lt_one zero_lt_one (by norm_num) zero_lt_one hw
    hM_level hM_approx⟩

end Papers.arxiv_2104_13098
