module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.BlossomRotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating Forest State and Stage Invariants for Edmonds' Weighted Blossom Algorithm

This module defines the primal-dual alternating-forest state `BlossomState` for Edmonds' weighted
blossom algorithm, its forest-independent invariant `CoreValid` and full stage invariant
`ForestValid`, initialization `initState`, post-stage reset `resetForest`, root replacement
`replaceRoot`, and the termination optimality certificate.

## Main definitions

* `Papers.arxiv_2112_10199.BLabel`: alternating-forest label (`free`, `even`, `odd`).
* `Papers.arxiv_2112_10199.BlossomState`: primal-dual blossom forest state.
* `Papers.arxiv_2112_10199.CoreValid`: forest-independent primal-dual partition invariant.
* `Papers.arxiv_2112_10199.ForestValid`: full stage invariant extending `CoreValid`.
* `Papers.arxiv_2112_10199.exposedPosCount`: count of exposed vertices with positive dual.
* `Papers.arxiv_2112_10199.stagePotential`: stage termination potential `Ψ(st) ≤ 3 * N`.
* `Papers.arxiv_2112_10199.initState` and `resetForest`: initial and post-stage states.

## Main results

* `CoreValid.isMaxWeightMatching_of_exposedPosCount_zero`: optimality when `exposedPosCount = 0`.
* `resetForestFrom_valid` and `initState_valid`: initial and post-stage forest validity.
* `replaceRoot_spec`: structural specification of top-level root replacement.
-/

public section

namespace Papers.arxiv_2112_10199

/-! ### Forest state and basic queries -/

/-- Alternating-forest label for each top-level blossom in `roots`. -/
inductive BLabel where
  | free
  | even
  | odd
  deriving DecidableEq, Repr

/-- Complete primal-dual alternating-forest state on `Fin N`. -/
structure BlossomState (N : ℕ) where
  /-- Current symmetric matching map. -/
  mate : Fin N → Option (Fin N)
  /-- Nonnegative vertex dual potentials. -/
  y : Fin N → ℝ
  /-- Top-level blossom trees partitioning `Fin N`. -/
  roots : List (BlossomTree N)
  /-- Alternating-forest label indexed by each root blossom's base vertex. -/
  lbl : Fin N → BLabel
  /-- For an `.odd` root `B_T`, stores `(w_T, w_S)` with `w_T ∈ B_T.verts`, `w_S ∈ B_S.verts`
  for its tight `.even` parent `B_S`. -/
  parentEdge : Fin N → Option (Fin N × Fin N)
  /-- Strictly increasing tree depth along alternating paths, indexed by root base vertex. -/
  depth : Fin N → ℕ

/-- Find the first root blossom in `roots` containing vertex `u`. -/
@[expose] def findRoot {N : ℕ} (u : Fin N) : List (BlossomTree N) → Option (BlossomTree N)
  | [] => none
  | B :: rest => if u ∈ B.verts then some B else findRoot u rest

/-- Lookup the top-level root blossom containing `u`, defaulting to `.leaf u` if absent. -/
@[expose] def rootOf {N : ℕ} (roots : List (BlossomTree N)) (u : Fin N) : BlossomTree N :=
  (findRoot u roots).getD (.leaf u)

/-- Label of vertex `u` inherited from its top-level root blossom. -/
@[expose] def vertexLabel {N : ℕ} (dflt : Fin N) (st : BlossomState N) (u : Fin N) : BLabel :=
  st.lbl ((rootOf st.roots u).base dflt)

/-- Vertices sharing the same top-level root base have the same `vertexLabel`. -/
theorem vertexLabel_eq_of_rootOf_base_eq {N : ℕ} {dflt : Fin N} {st : BlossomState N}
    {u v : Fin N} (h : (rootOf st.roots u).base dflt = (rootOf st.roots v).base dflt) :
    vertexLabel dflt st u = vertexLabel dflt st v := by
  unfold vertexLabel; rw [h]

/-- `vertexLabel` is unchanged between states sharing the same root base and label map. -/
theorem vertexLabel_congr {N : ℕ} {dflt : Fin N} {st₁ st₂ : BlossomState N} {u : Fin N}
    (hr : (rootOf st₁.roots u).base dflt = (rootOf st₂.roots u).base dflt)
    (hl : st₁.lbl ((rootOf st₁.roots u).base dflt) = st₂.lbl ((rootOf st₁.roots u).base dflt)) :
    vertexLabel dflt st₁ u = vertexLabel dflt st₂ u := by
  unfold vertexLabel; rw [← hr, hl]

/-- `vertexLabel` evaluates to `st.lbl (B.base dflt)` whenever `rootOf st.roots u = B`. -/
theorem vertexLabel_of_rootOf_eq {N : ℕ} {dflt : Fin N} {st : BlossomState N} {u : Fin N}
    {B : BlossomTree N} (h : rootOf st.roots u = B) :
    vertexLabel dflt st u = st.lbl (B.base dflt) := by
  unfold vertexLabel; rw [h]

/-- Dual slack `edgeDual y blossoms u v - G.w u v` of edge `(u, v)`. -/
@[expose] noncomputable def edgeSlack {N : ℕ} (G : WeightedGraph N) (y : Fin N → ℝ)
    (blossoms : List (Finset (Fin N) × ℝ)) (u v : Fin N) : ℝ :=
  edgeDual y blossoms u v - G.w u v

/-- Zero slack characterizes tight edges. -/
theorem edgeSlack_eq_zero_iff {N : ℕ} {G : WeightedGraph N} {y : Fin N → ℝ}
    {bs : List (Finset (Fin N) × ℝ)} {u v : Fin N} :
    edgeSlack G y bs u v = 0 ↔ G.w u v = edgeDual y bs u v := by
  unfold edgeSlack; constructor <;> intro h <;> linarith

/-- Nonnegative slack characterizes dual-feasible edges. -/
theorem edgeSlack_nonneg_iff {N : ℕ} {G : WeightedGraph N} {y : Fin N → ℝ}
    {bs : List (Finset (Fin N) × ℝ)} {u v : Fin N} :
    0 ≤ edgeSlack G y bs u v ↔ G.w u v ≤ edgeDual y bs u v := by
  unfold edgeSlack; constructor <;> intro h <;> linarith

/-- Strictly positive slack characterizes slack edges. -/
theorem edgeSlack_pos_iff {N : ℕ} {G : WeightedGraph N} {y : Fin N → ℝ}
    {bs : List (Finset (Fin N) × ℝ)} {u v : Fin N} :
    0 < edgeSlack G y bs u v ↔ G.w u v < edgeDual y bs u v := by
  unfold edgeSlack; constructor <;> intro h <;> linarith

/-- Difference of `edgeSlack` under two duals equals the difference of `edgeDual`. -/
theorem edgeSlack_sub_edgeSlack {N : ℕ} {G : WeightedGraph N} {y₁ y₂ : Fin N → ℝ}
    {b₁ b₂ : List (Finset (Fin N) × ℝ)} {u v : Fin N} :
    edgeSlack G y₁ b₁ u v - edgeSlack G y₂ b₂ u v = edgeDual y₁ b₁ u v - edgeDual y₂ b₂ u v := by
  unfold edgeSlack; ring

/-- Adding edge weight back to `edgeSlack` recovers `edgeDual`. -/
theorem edgeSlack_add_w {N : ℕ} {G : WeightedGraph N} {y : Fin N → ℝ}
    {bs : List (Finset (Fin N) × ℝ)} {u v : Fin N} :
    edgeSlack G y bs u v + G.w u v = edgeDual y bs u v := by
  unfold edgeSlack; ring

/-- Boolean test for whether vertex `u` is exposed with strictly positive dual `y u > 0`. -/
@[expose] noncomputable def isExposedPos {N : ℕ} (mate : Fin N → Option (Fin N))
    (y : Fin N → ℝ) (u : Fin N) : Bool :=
  match mate u with
  | none => @decide (0 < y u) (Classical.propDecidable _)
  | some _ => false

/-- Finset of exposed vertices with strictly positive dual potential `y u > 0`. -/
@[expose] noncomputable def exposedPosSet {N : ℕ} (mate : Fin N → Option (Fin N))
    (y : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun u => isExposedPos mate y u = true

/-- Membership characterization for `exposedPosSet`. -/
theorem mem_exposedPosSet_iff {N : ℕ} {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ}
    {u : Fin N} : u ∈ exposedPosSet mate y ↔ mate u = none ∧ 0 < y u := by
  rw [exposedPosSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, isExposedPos]
  cases mate u with
  | none => simp
  | some v => simp

/-- Number of exposed vertices with strictly positive dual potential `y u > 0`. -/
@[expose] noncomputable def exposedPosCount {N : ℕ} (mate : Fin N → Option (Fin N))
    (y : Fin N → ℝ) : ℕ :=
  (exposedPosSet mate y).card

/-- Strict subset of `exposedPosSet` strictly decreases `exposedPosCount`. -/
theorem exposedPosCount_lt_of_ssubset {N : ℕ} {m₁ m₂ : Fin N → Option (Fin N)}
    {y₁ y₂ : Fin N → ℝ} (h : exposedPosSet m₁ y₁ ⊂ exposedPosSet m₂ y₂) :
    exposedPosCount m₁ y₁ < exposedPosCount m₂ y₂ :=
  Finset.card_lt_card h

/-- Subset of `exposedPosSet` gives `exposedPosCount` monotonicity. -/
theorem exposedPosCount_le_of_subset {N : ℕ} {m₁ m₂ : Fin N → Option (Fin N)}
    {y₁ y₂ : Fin N → ℝ} (h : exposedPosSet m₁ y₁ ⊆ exposedPosSet m₂ y₂) :
    exposedPosCount m₁ y₁ ≤ exposedPosCount m₂ y₂ :=
  Finset.card_le_card h

/-- Set of vertices currently belonging to `.even` (`S`) top-level blossoms. -/
@[expose] def sVerts {N : ℕ} (dflt : Fin N) (st : BlossomState N) : Finset (Fin N) :=
  Finset.univ.filter fun u => vertexLabel dflt st u = .even

/-- Membership characterization for `sVerts`. -/
@[simp] theorem mem_sVerts_iff {N : ℕ} {dflt : Fin N} {st : BlossomState N} {u : Fin N} :
    u ∈ sVerts dflt st ↔ vertexLabel dflt st u = .even := by
  unfold sVerts; simp

/-- Total number of nontrivial `node` subtrees inside non-`.even` top-level roots. -/
@[expose] def nonEvenNodes {N : ℕ} (dflt : Fin N) (st : BlossomState N) : ℕ :=
  (st.roots.map fun B => if st.lbl (B.base dflt) = .even then 0 else B.countNodes).sum

/-- `nonEvenNodes` does not increase on the same root list when every `.even` root stays `.even`. -/
theorem nonEvenNodes_le_of_same_roots {N : ℕ} {dflt : Fin N} {st₁ st₂ : BlossomState N}
    (hr : st₂.roots = st₁.roots)
    (hl : ∀ B ∈ st₁.roots, st₁.lbl (B.base dflt) = .even → st₂.lbl (B.base dflt) = .even) :
    nonEvenNodes dflt st₂ ≤ nonEvenNodes dflt st₁ := by
  unfold nonEvenNodes
  rw [hr]
  have haux : ∀ l : List (BlossomTree N),
      (∀ B ∈ l, st₁.lbl (B.base dflt) = .even → st₂.lbl (B.base dflt) = .even) →
      (l.map fun B => if st₂.lbl (B.base dflt) = .even then 0 else B.countNodes).sum ≤
        (l.map fun B => if st₁.lbl (B.base dflt) = .even then 0 else B.countNodes).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons B rest ih =>
      intro hall
      simp only [List.map_cons, List.sum_cons]
      have hB := hall B List.mem_cons_self
      have hrest := ih fun x hx => hall x (List.mem_cons_of_mem B hx)
      by_cases h1 : st₁.lbl (B.base dflt) = .even
      · rw [ite_eq_left h1, ite_eq_left (hB h1)]; omega
      · rw [ite_eq_right h1]; split_ifs <;> omega
  exact haux st₁.roots hl

/-- `nonEvenNodes` is preserved when mapping `roots` by a base-label- and `countNodes`-preserving
function. -/
theorem nonEvenNodes_eq_of_map {N : ℕ} {dflt : Fin N} {st₁ st₂ : BlossomState N}
    {f : BlossomTree N → BlossomTree N} (hr : st₂.roots = st₁.roots.map f)
    (hl : ∀ B ∈ st₁.roots,
      st₂.lbl ((f B).base dflt) = st₁.lbl (B.base dflt) ∧ (f B).countNodes = B.countNodes) :
    nonEvenNodes dflt st₂ = nonEvenNodes dflt st₁ := by
  unfold nonEvenNodes
  rw [hr, List.map_map]
  congr 1; apply List.map_congr_left
  intro B hB
  dsimp only [Function.comp_apply]
  rw [(hl B hB).1, (hl B hB).2]

/-- Shrinking a cycle `cs` into a new `.even` root `B_new` cannot increase `nonEvenNodes`. -/
theorem nonEvenNodes_le_of_shrink_perm {N : ℕ} {dflt : Fin N} {st₁ st₂ : BlossomState N}
    {B_new : BlossomTree N} {cs rest_roots : List (BlossomTree N)}
    (hr2 : st₂.roots = B_new :: rest_roots)
    (hperm : st₁.roots.Perm (cs ++ rest_roots))
    (hnew_ev : st₂.lbl (B_new.base dflt) = .even)
    (hrest : ∀ B ∈ rest_roots, st₂.lbl (B.base dflt) = st₁.lbl (B.base dflt)) :
    nonEvenNodes dflt st₂ ≤ nonEvenNodes dflt st₁ := by
  unfold nonEvenNodes
  have hperm_sum := (hperm.map (fun B =>
    if st₁.lbl (B.base dflt) = .even then 0 else B.countNodes)).sum_eq
  have hrest_eq :
      (rest_roots.map fun B => if st₂.lbl (B.base dflt) = .even then 0 else B.countNodes).sum =
      (rest_roots.map fun B => if st₁.lbl (B.base dflt) = .even then 0 else B.countNodes).sum := by
    congr 1; apply List.map_congr_left
    intro B hB; rw [hrest B hB]
  rw [hr2, List.map_cons, List.sum_cons, hnew_ev, ite_eq_left rfl, zero_add, hrest_eq, hperm_sum,
    List.map_append, List.sum_append]
  omega

/-- Expanding a non-`.even` node `B_T` into its children `cs` strictly decreases `nonEvenNodes`. -/
theorem nonEvenNodes_lt_of_expand_perm {N : ℕ} {dflt : Fin N} {st₁ st₂ : BlossomState N}
    {B_T : BlossomTree N} {cs rest_roots : List (BlossomTree N)}
    (hr2 : st₂.roots = cs ++ rest_roots)
    (hperm : st₁.roots.Perm (B_T :: rest_roots))
    (hBT_ne : st₁.lbl (B_T.base dflt) ≠ .even)
    (hBT_cnt : B_T.countNodes = 1 + (cs.map BlossomTree.countNodes).sum)
    (hrest : ∀ B ∈ rest_roots, st₂.lbl (B.base dflt) = st₁.lbl (B.base dflt)) :
    nonEvenNodes dflt st₂ < nonEvenNodes dflt st₁ := by
  unfold nonEvenNodes
  have hperm_sum := (hperm.map (fun B =>
    if st₁.lbl (B.base dflt) = .even then 0 else B.countNodes)).sum_eq
  have hrest_eq :
      (rest_roots.map fun B => if st₂.lbl (B.base dflt) = .even then 0 else B.countNodes).sum =
      (rest_roots.map fun B => if st₁.lbl (B.base dflt) = .even then 0 else B.countNodes).sum := by
    congr 1; apply List.map_congr_left
    intro B hB; rw [hrest B hB]
  have hcs_le :
      (cs.map fun c => if st₂.lbl (c.base dflt) = .even then 0 else c.countNodes).sum ≤
        (cs.map BlossomTree.countNodes).sum := by
    have haux : ∀ l : List (BlossomTree N),
        (l.map fun c => if st₂.lbl (c.base dflt) = .even then 0 else c.countNodes).sum ≤
          (l.map BlossomTree.countNodes).sum := by
      intro l; induction l with
      | nil => simp
      | cons c r ih => simp only [List.map_cons, List.sum_cons]; split_ifs <;> omega
    exact haux cs
  rw [hr2, List.map_append, List.sum_append, hrest_eq, hperm_sum, List.map_cons, List.sum_cons,
    ite_eq_right hBT_ne]
  omega

/-- Stage potential `Ψ(st) = 2 * (N - |S|) + nonEvenNodes(st) ≤ 3 * N`. -/
@[expose] def stagePotential {N : ℕ} (dflt : Fin N) (st : BlossomState N) : ℕ :=
  2 * (N - (sVerts dflt st).card) + nonEvenNodes dflt st

/-- Growing `sVerts` without increasing `nonEvenNodes` strictly decreases `stagePotential`. -/
theorem stagePotential_lt_of_sVerts_lt {N : ℕ} {dflt : Fin N} {st₁ st₂ : BlossomState N}
    (hs : (sVerts dflt st₁).card < (sVerts dflt st₂).card)
    (hn : nonEvenNodes dflt st₂ ≤ nonEvenNodes dflt st₁) :
    stagePotential dflt st₂ < stagePotential dflt st₁ := by
  have hle : (sVerts dflt st₂).card ≤ N :=
    (Finset.card_le_univ _).trans (by simp)
  unfold stagePotential; omega

/-- Growing `sVerts` without increasing `nonEvenNodes` decreases `stagePotential` by at least
`2`. -/
theorem stagePotential_add_two_le_of_sVerts_lt {N : ℕ} {dflt : Fin N} {st₁ st₂ : BlossomState N}
    (hs : (sVerts dflt st₁).card < (sVerts dflt st₂).card)
    (hn : nonEvenNodes dflt st₂ ≤ nonEvenNodes dflt st₁) :
    stagePotential dflt st₂ + 2 ≤ stagePotential dflt st₁ := by
  have hle : (sVerts dflt st₂).card ≤ N :=
    (Finset.card_le_univ _).trans (by simp)
  unfold stagePotential; omega

/-- Strictly decreasing `nonEvenNodes` without shrinking `sVerts` strictly decreases
`stagePotential`. -/
theorem stagePotential_lt_of_nonEvenNodes_lt {N : ℕ} {dflt : Fin N} {st₁ st₂ : BlossomState N}
    (hs : (sVerts dflt st₁).card ≤ (sVerts dflt st₂).card)
    (hn : nonEvenNodes dflt st₂ < nonEvenNodes dflt st₁) :
    stagePotential dflt st₂ < stagePotential dflt st₁ := by
  unfold stagePotential; omega

/-- Equal `sVerts` and `nonEvenNodes` imply equal `stagePotential`. -/
theorem stagePotential_congr {N : ℕ} {dflt : Fin N} {st₁ st₂ : BlossomState N}
    (hs : sVerts dflt st₁ = sVerts dflt st₂)
    (hn : nonEvenNodes dflt st₁ = nonEvenNodes dflt st₂) :
    stagePotential dflt st₁ = stagePotential dflt st₂ := by
  unfold stagePotential; rw [hs, hn]

/-- Replace the first root in `roots` whose base equals `old.base dflt` by `newB`. -/
@[expose] def replaceRoot {N : ℕ} (dflt : Fin N) (old newB : BlossomTree N) :
    List (BlossomTree N) → List (BlossomTree N)
  | [] => []
  | B :: rest =>
    if B.base dflt = old.base dflt then newB :: rest else B :: replaceRoot dflt old newB rest

/-! ### Dual-list invariance lemmas -/

/-- `edgeDual` is invariant under permutations of the odd-set dual list. -/
theorem edgeDual_eq_of_perm {N : ℕ} {y : Fin N → ℝ}
    {bs₁ bs₂ : List (Finset (Fin N) × ℝ)} (hp : bs₁.Perm bs₂) (u v : Fin N) :
    edgeDual y bs₁ u v = edgeDual y bs₂ u v :=
  edgeDual_perm y hp u v

/-- Prepending a zero-dual odd set leaves `edgeDual` unchanged. -/
theorem edgeDual_cons_zero {N : ℕ} (y : Fin N → ℝ) (S : Finset (Fin N))
    (bs : List (Finset (Fin N) × ℝ)) (u v : Fin N) :
    edgeDual y ((S, (0 : ℝ)) :: bs) u v = edgeDual y bs u v := by
  rw [edgeDual_cons]; simp

/-- `IsDualFeasible` is invariant under permutations of the odd-set dual list. -/
theorem isDualFeasible_of_perm {N : ℕ} {G : WeightedGraph N} {y : Fin N → ℝ}
    {bs₁ bs₂ : List (Finset (Fin N) × ℝ)} (hp : bs₁.Perm bs₂)
    (hd : IsDualFeasible G y bs₁) : IsDualFeasible G y bs₂ := by
  refine ⟨hd.1, fun bz hbz => hd.2.1 bz (hp.mem_iff.mpr hbz), fun u v hne => ?_⟩
  rw [← edgeDual_eq_of_perm hp u v]
  exact hd.2.2 u v hne

/-- `BlossomTree.Tight` is preserved when `edgeDual` is pointwise identical. -/
theorem tight_of_edgeDual_eq {N : ℕ} {G : WeightedGraph N} {y₁ y₂ : Fin N → ℝ}
    {bs₁ bs₂ : List (Finset (Fin N) × ℝ)}
    (heq : ∀ u v, edgeDual y₁ bs₁ u v = edgeDual y₂ bs₂ u v) {B : BlossomTree N}
    (ht : B.Tight G y₁ bs₁) : B.Tight G y₂ bs₂ := by
  induction B using BlossomTree.ind with
  | hleaf _ => exact BlossomTree.tight_leaf _ _ _ _
  | hnode cs es z ih =>
    rw [BlossomTree.tight_node_iff] at ht ⊢
    exact ⟨fun c hc => ih c hc (ht.1 c hc), fun e he => (ht.2 e he).trans (heq e.1 e.2)⟩

/-- `BlossomTree.Tight` is invariant under permutations of the odd-set dual list. -/
theorem tight_of_perm {N : ℕ} {G : WeightedGraph N} {y : Fin N → ℝ}
    {bs₁ bs₂ : List (Finset (Fin N) × ℝ)} (hp : bs₁.Perm bs₂) {B : BlossomTree N}
    (ht : B.Tight G y bs₁) : B.Tight G y bs₂ :=
  tight_of_edgeDual_eq (edgeDual_eq_of_perm hp) ht

/-! ### Forest-independent invariant `CoreValid` and stage invariant `ForestValid` -/

/-- Forest-independent primal-dual partition invariant on `(mate, y, roots)`. -/
structure CoreValid {N : ℕ} (G : WeightedGraph N) (dflt : Fin N)
    (mate : Fin N → Option (Fin N)) (y : Fin N → ℝ) (roots : List (BlossomTree N)) : Prop where
  /-- Current matching is symmetric and loopless. -/
  matching : IsMatching mate
  /-- Vertex and blossom duals are LP-feasible. -/
  dualFeasible : IsDualFeasible G y (BlossomTree.forestOddDuals roots)
  /-- Every matched edge is dual-tight. -/
  matchedTight : ∀ u v : Fin N, mate u = some v →
    G.w u v = edgeDual y (BlossomTree.forestOddDuals roots) u v
  /-- Every top-level root is a valid blossom tree. -/
  rootsValid : ∀ B ∈ roots, B.Valid
  /-- Every top-level root satisfies the internal matching invariant. -/
  rootsMatches : ∀ B ∈ roots, B.Matches mate dflt
  /-- Every top-level root satisfies internal cycle-edge tightness. -/
  rootsTight : ∀ B ∈ roots, B.Tight G y (BlossomTree.forestOddDuals roots)
  /-- Top-level root vertex sets are pairwise disjoint. -/
  rootsDisj : ∀ (i j : ℕ) (hi : i < roots.length) (hj : j < roots.length),
    i ≠ j → Disjoint (roots[i]'hi).verts (roots[j]'hj).verts
  /-- Top-level roots cover all vertices in `Fin N`. -/
  rootsCover : ∀ u : Fin N, ∃ B ∈ roots, u ∈ B.verts

namespace CoreValid

/-- Distinct roots in a valid core state have disjoint vertex sets. -/
theorem disjoint_of_ne {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    (hc : CoreValid G dflt mate y roots) {B₁ B₂ : BlossomTree N}
    (h1 : B₁ ∈ roots) (h2 : B₂ ∈ roots) (hne : B₁ ≠ B₂) :
    Disjoint B₁.verts B₂.verts := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
  exact hc.rootsDisj i j hi hj fun h => hne (by subst h; rfl)

/-- Two roots sharing a vertex are equal. -/
theorem eq_of_mem_verts {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    (hc : CoreValid G dflt mate y roots) {B₁ B₂ : BlossomTree N} {u : Fin N}
    (h1 : B₁ ∈ roots) (h2 : B₂ ∈ roots) (hu1 : u ∈ B₁.verts) (hu2 : u ∈ B₂.verts) :
    B₁ = B₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hc.disjoint_of_ne h1 h2 hne) hu1 hu2

/-- Two roots sharing the same base vertex are equal. -/
theorem eq_of_base_eq {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    (hc : CoreValid G dflt mate y roots) {B₁ B₂ : BlossomTree N}
    (h1 : B₁ ∈ roots) (h2 : B₂ ∈ roots) (hb : B₁.base dflt = B₂.base dflt) :
    B₁ = B₂ :=
  hc.eq_of_mem_verts h1 h2 (BlossomTree.base_mem_verts (hc.rootsValid B₁ h1))
    (hb ▸ BlossomTree.base_mem_verts (hc.rootsValid B₂ h2))

/-- The root list has no duplicates. -/
theorem roots_nodup {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    (hc : CoreValid G dflt mate y roots) : roots.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
  dsimp only at hEq
  apply Fin.ext
  by_contra hne
  have hd := hc.rootsDisj i j hi hj hne
  have hb := BlossomTree.base_mem_verts (dflt := dflt) (hc.rootsValid _ (List.getElem_mem hi))
  exact Finset.disjoint_left.mp hd hb (hEq ▸ hb)

/-- `findRoot u roots` returns `some B` with `B ∈ roots` and `u ∈ B.verts`. -/
theorem findRoot_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    (hc : CoreValid G dflt mate y roots) (u : Fin N) :
    ∃ B ∈ roots, findRoot u roots = some B ∧ u ∈ B.verts := by
  have haux : ∀ (l : List (BlossomTree N)), (∃ B ∈ l, u ∈ B.verts) →
      ∃ B ∈ l, findRoot u l = some B ∧ u ∈ B.verts := by
    intro l
    induction l with
    | nil => rintro ⟨_, h, _⟩; cases h
    | cons B rest ih =>
      intro hex
      by_cases hu : u ∈ B.verts
      · exact ⟨B, List.mem_cons_self, by simp [findRoot, hu], hu⟩
      · have hrest : ∃ B' ∈ rest, u ∈ B'.verts := by
          obtain ⟨B', hB', hu'⟩ := hex
          rcases List.mem_cons.mp hB' with rfl | hr
          · exact absurd hu' hu
          · exact ⟨B', hr, hu'⟩
        obtain ⟨B', hB', hfind, hu'⟩ := ih hrest
        exact ⟨B', List.mem_cons_of_mem B hB', by simp [findRoot, hu, hfind], hu'⟩
  exact haux roots (hc.rootsCover u)

/-- `rootOf roots u` is the unique root blossom containing `u`. -/
theorem rootOf_mem {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    (hc : CoreValid G dflt mate y roots) (u : Fin N) :
    rootOf roots u ∈ roots ∧ u ∈ (rootOf roots u).verts := by
  obtain ⟨B, hB, hfind, hu⟩ := hc.findRoot_spec u
  simp only [rootOf, hfind, Option.getD_some]
  exact ⟨hB, hu⟩

/-- If `B ∈ roots` and `u ∈ B.verts`, then `rootOf roots u = B`. -/
theorem rootOf_eq {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    (hc : CoreValid G dflt mate y roots) {B : BlossomTree N} (hB : B ∈ roots) {u : Fin N}
    (hu : u ∈ B.verts) : rootOf roots u = B :=
  hc.eq_of_mem_verts (hc.rootOf_mem u).1 hB (hc.rootOf_mem u).2 hu

/-- Every exposed vertex is the base of its top-level root blossom. -/
theorem eq_base_of_mate_none {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    (hc : CoreValid G dflt mate y roots) {B : BlossomTree N} (hB : B ∈ roots) {u : Fin N}
    (hu : u ∈ B.verts) (hnone : mate u = none) : u = B.base dflt := by
  by_contra hne
  obtain ⟨v, _, hmv⟩ := BlossomTree.internal_matched_of_matches hc.matching
    (hc.rootsValid B hB) (hc.rootsMatches B hB) u hu hne
  rw [hnone] at hmv; cases hmv

/-- Every root blossom has height strictly less than `N`. -/
theorem height_lt_N {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    (hc : CoreValid G dflt mate y roots) {B : BlossomTree N} (hB : B ∈ roots) :
    B.height < N := by
  have h1 := BlossomTree.height_lt_card_verts (hc.rootsValid B hB)
  have h2 : B.verts.card ≤ N := by
    calc B.verts.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
      _ = N := Fintype.card_fin N
  omega

/-- **Optimality Certificate**: when `exposedPosCount mate y = 0`, `mate` is a maximum-weight
matching of `G`. -/
theorem isMaxWeightMatching_of_exposedPosCount_zero {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    (hc : CoreValid G dflt mate y roots) (hzero : exposedPosCount mate y = 0) :
    IsMaxWeightMatching G mate := by
  refine isMaxWeightMatching_of_complementarySlackness hc.matching hc.dualFeasible
    hc.matchedTight ?_ ?_
  · intro u hnone
    have hnn := hc.dualFeasible.1 u
    by_contra hne
    have hpos : 0 < y u := lt_of_le_of_ne hnn (Ne.symm hne)
    have hmem : u ∈ exposedPosSet mate y := mem_exposedPosSet_iff.mpr ⟨hnone, hpos⟩
    have hcard : 0 < exposedPosCount mate y := Finset.card_pos.mpr ⟨u, hmem⟩
    omega
  · intro bz hbz _
    obtain ⟨B, hB, hbz_B⟩ := List.mem_flatMap.mp hbz
    exact BlossomTree.oddDuals_full_of_matches hc.matching (hc.rootsValid B hB)
      (hc.rootsMatches B hB) bz hbz_B

/-- If `B.base dflt` is matched to `v`, then `v` is the base of a distinct root `B' ∈ roots`. -/
theorem mate_base_eq_other_base {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    (hc : CoreValid G dflt mate y roots) {B : BlossomTree N} (hB : B ∈ roots) {v : Fin N}
    (hmat : mate (B.base dflt) = some v) :
    ∃ B' ∈ roots, B' ≠ B ∧ v = B'.base dflt := by
  obtain ⟨B', hB', hvB'⟩ := hc.rootsCover v
  have hne_B : B' ≠ B := by
    intro hEq
    have hvB : v ∈ B.verts := hEq ▸ hvB'
    have hsub : B.verts ⊆ internalMatched mate B.verts := by
      intro x hx
      by_cases hxb : x = B.base dflt
      · subst hxb; exact mem_internalMatched_iff.mpr ⟨hx, v, hvB, hmat⟩
      · exact mem_internalMatched_iff.mpr ⟨hx, BlossomTree.internal_matched_of_matches
          hc.matching (hc.rootsValid B hB) (hc.rootsMatches B hB) x hx hxb⟩
    have hodd := BlossomTree.odd_card_verts (hc.rootsValid B hB)
    have hle := card_internalMatched_le hc.matching hodd
    have hge := Finset.card_le_card hsub
    obtain ⟨q, hq⟩ := hodd
    omega
  have hv_base : v = B'.base dflt := by
    by_contra hne_b
    obtain ⟨w, hwB', hmw⟩ := BlossomTree.internal_matched_of_matches hc.matching
      (hc.rootsValid B' hB') (hc.rootsMatches B' hB') v hvB' hne_b
    have hvu := (hc.matching _ _ hmat).2
    rw [hvu] at hmw
    have hEq : B.base dflt = w := Option.some.inj hmw
    exact Finset.disjoint_left.mp (hc.disjoint_of_ne hB hB' hne_B.symm)
      (BlossomTree.base_mem_verts (hc.rootsValid B hB)) (hEq ▸ hwB')
  exact ⟨B', hB', hne_B, hv_base⟩

end CoreValid

/-- Complete primal-dual alternating-forest invariant for a stage of Edmonds' weighted blossom
algorithm on `G`. -/
structure ForestValid {N : ℕ} (G : WeightedGraph N) (dflt : Fin N) (st : BlossomState N) :
    Prop where
  /-- Forest-independent primal-dual partition invariant. -/
  core : CoreValid G dflt st.mate st.y st.roots
  /-- Every `.even` root is either an exposed tree root at depth `0`, or matched at its base to
  the base of an `.odd` root of strictly smaller depth. -/
  evenSpec : ∀ B ∈ st.roots, st.lbl (B.base dflt) = .even →
    (st.mate (B.base dflt) = none ∧ st.depth (B.base dflt) = 0) ∨
    (∃ B_T ∈ st.roots, st.lbl (B_T.base dflt) = .odd ∧
      st.mate (B.base dflt) = some (B_T.base dflt) ∧
      st.depth (B_T.base dflt) < st.depth (B.base dflt))
  /-- Every `.odd` root is matched at its base to the base of an `.even` root of strictly larger
  depth, and carries a tight `parentEdge (w_T, w_S)` to an `.even` root of smaller depth. -/
  oddSpec : ∀ B_T ∈ st.roots, st.lbl (B_T.base dflt) = .odd →
    (∃ B_E ∈ st.roots, st.lbl (B_E.base dflt) = .even ∧
      st.mate (B_T.base dflt) = some (B_E.base dflt) ∧
      st.depth (B_T.base dflt) < st.depth (B_E.base dflt)) ∧
    (∃ (B_S : BlossomTree N) (w_T w_S : Fin N),
      B_S ∈ st.roots ∧ st.lbl (B_S.base dflt) = .even ∧
      st.parentEdge (B_T.base dflt) = some (w_T, w_S) ∧
      w_T ∈ B_T.verts ∧ w_S ∈ B_S.verts ∧
      G.w w_T w_S = edgeDual st.y (BlossomTree.forestOddDuals st.roots) w_T w_S ∧
      st.depth (B_S.base dflt) < st.depth (B_T.base dflt))
  /-- Every `.free` root is either exposed with `y = 0`, or matched at its base to the base of
  another `.free` root. -/
  freeSpec : ∀ B_F ∈ st.roots, st.lbl (B_F.base dflt) = .free →
    (st.mate (B_F.base dflt) = none ∧ st.y (B_F.base dflt) = 0) ∨
    (∃ B_F' ∈ st.roots, st.lbl (B_F'.base dflt) = .free ∧
      st.mate (B_F.base dflt) = some (B_F'.base dflt))

namespace ForestValid

/-- `vertexLabel dflt st u` equals `st.lbl (B.base dflt)` whenever `u ∈ B.verts`. -/
theorem vertexLabel_eq {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) {B : BlossomTree N} (hB : B ∈ st.roots) {u : Fin N}
    (hu : u ∈ B.verts) : vertexLabel dflt st u = st.lbl (B.base dflt) := by
  unfold vertexLabel; rw [hv.core.rootOf_eq hB hu]

/-- Every top-level root's non-`.even` `countNodes` sum is at most `N`. -/
theorem nonEvenNodes_le {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) : nonEvenNodes dflt st ≤ N := by
  have h1 : nonEvenNodes dflt st ≤ (st.roots.map fun B => B.verts.card).sum := by
    unfold nonEvenNodes
    have haux : ∀ (l : List (BlossomTree N)), (∀ B ∈ l, B.Valid) →
        (l.map fun B => if st.lbl (B.base dflt) = .even then 0 else B.countNodes).sum ≤
          (l.map fun B => B.verts.card).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons B rest ih =>
        intro hval
        simp only [List.map_cons, List.sum_cons]
        have hB := BlossomTree.countNodes_le (hval B List.mem_cons_self)
        have hrest := ih (fun x hx => hval x (List.mem_cons_of_mem B hx))
        split_ifs <;> omega
    exact haux st.roots hv.core.rootsValid
  have h2 : (st.roots.map fun B => B.verts.card).sum ≤ N := by
    rw [← BlossomTree.card_foldl_union_of_disjoint st.roots hv.core.rootsDisj]
    calc (st.roots.foldl (fun (acc : Finset (Fin N)) (c : BlossomTree N) => acc ∪ c.verts) ∅).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
      _ = N := Fintype.card_fin N
  omega

/-- The stage potential `stagePotential dflt st` is at most `3 * N`. -/
theorem stagePotential_le {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) : stagePotential dflt st ≤ 3 * N := by
  unfold stagePotential
  have h := hv.nonEvenNodes_le
  omega

/-- If `exposedPosCount st.mate st.y > 0`, there is an exposed `.even` root with `y > 0`. -/
theorem exists_even_root_of_exposedPosCount_pos {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {st : BlossomState N} (hv : ForestValid G dflt st)
    (hpos : 0 < exposedPosCount st.mate st.y) :
    ∃ R ∈ st.roots, st.lbl (R.base dflt) = .even ∧ st.mate (R.base dflt) = none ∧
      0 < st.y (R.base dflt) := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  obtain ⟨hnone, hypos⟩ := mem_exposedPosSet_iff.mp hu
  obtain ⟨R, hR, huR⟩ := hv.core.rootsCover u
  have hbase : u = R.base dflt := hv.core.eq_base_of_mate_none hR huR hnone
  subst hbase
  cases hlbl : st.lbl (R.base dflt) with
  | even => exact ⟨R, hR, hlbl, hnone, hypos⟩
  | odd =>
    obtain ⟨⟨B_E, _, _, hmat, _⟩, _⟩ := hv.oddSpec R hR hlbl
    rw [hnone] at hmat; cases hmat
  | free =>
    rcases hv.freeSpec R hR hlbl with ⟨_, hy0⟩ | ⟨_, _, _, hmat⟩
    · linarith
    · rw [hnone] at hmat; cases hmat

end ForestValid

/-- `exposedPosCount` is at most `N`. -/
theorem exposedPosCount_le {N : ℕ} (mate : Fin N → Option (Fin N)) (y : Fin N → ℝ) :
    exposedPosCount mate y ≤ N := by
  unfold exposedPosCount exposedPosSet
  calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin N)).card :=
        Finset.card_filter_le _ _
    _ = N := Fintype.card_fin N

/-! ### Resetting and initializing the alternating forest -/

/-- Build a fresh alternating-forest state from `(mate, y, roots)` by marking every exposed
positive-dual vertex `.even` at depth `0` and all other vertices `.free`. -/
@[expose] noncomputable def resetForestFrom {N : ℕ} (mate : Fin N → Option (Fin N))
    (y : Fin N → ℝ) (roots : List (BlossomTree N)) : BlossomState N :=
  { mate := mate
    y := y
    roots := roots
    lbl := fun u => if isExposedPos mate y u = true then .even else .free
    parentEdge := fun _ => none
    depth := fun _ => 0 }

/-- Reset the alternating-forest labels of an existing state `st`. -/
@[expose] noncomputable def resetForest {N : ℕ} (st : BlossomState N) : BlossomState N :=
  resetForestFrom st.mate st.y st.roots

/-- Matching projection of `resetForestFrom`. -/
@[simp] theorem resetForestFrom_mate {N : ℕ} (mate : Fin N → Option (Fin N)) (y : Fin N → ℝ)
    (roots : List (BlossomTree N)) : (resetForestFrom mate y roots).mate = mate := rfl

/-- Vertex-dual projection of `resetForestFrom`. -/
@[simp] theorem resetForestFrom_y {N : ℕ} (mate : Fin N → Option (Fin N)) (y : Fin N → ℝ)
    (roots : List (BlossomTree N)) : (resetForestFrom mate y roots).y = y := rfl

/-- Root-list projection of `resetForestFrom`. -/
@[simp] theorem resetForestFrom_roots {N : ℕ} (mate : Fin N → Option (Fin N)) (y : Fin N → ℝ)
    (roots : List (BlossomTree N)) : (resetForestFrom mate y roots).roots = roots := rfl

/-- Label projection of `resetForestFrom`. -/
@[simp] theorem resetForestFrom_lbl {N : ℕ} (mate : Fin N → Option (Fin N)) (y : Fin N → ℝ)
    (roots : List (BlossomTree N)) (u : Fin N) :
    (resetForestFrom mate y roots).lbl u =
      if isExposedPos mate y u = true then .even else .free := rfl

/-- Matching projection of `resetForest`. -/
@[simp] theorem resetForest_mate {N : ℕ} (st : BlossomState N) :
    (resetForest st).mate = st.mate := rfl

/-- Vertex-dual projection of `resetForest`. -/
@[simp] theorem resetForest_y {N : ℕ} (st : BlossomState N) :
    (resetForest st).y = st.y := rfl

/-- Root-list projection of `resetForest`. -/
@[simp] theorem resetForest_roots {N : ℕ} (st : BlossomState N) :
    (resetForest st).roots = st.roots := rfl

/-- Helper equating `isExposedPos mate y u = true` with `mate u = none ∧ 0 < y u`. -/
theorem isExposedPos_eq_true_iff {N : ℕ} {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ}
    {u : Fin N} : isExposedPos mate y u = true ↔ mate u = none ∧ 0 < y u := by
  simpa only [exposedPosSet, Finset.mem_filter, Finset.mem_univ, true_and] using
    (mem_exposedPosSet_iff (mate := mate) (y := y) (u := u))

/-- Any `CoreValid` primal-dual state lifts to a full `ForestValid` state via `resetForestFrom`. -/
theorem resetForestFrom_valid {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    (hc : CoreValid G dflt mate y roots) :
    ForestValid G dflt (resetForestFrom mate y roots) := by
  refine { core := hc, evenSpec := ?_, oddSpec := ?_, freeSpec := ?_ }
  · intro B _ hlbl
    dsimp only [resetForestFrom] at hlbl
    by_cases h : isExposedPos mate y (B.base dflt) = true
    · exact Or.inl ⟨(isExposedPos_eq_true_iff.mp h).1, rfl⟩
    · rw [ite_eq_right h] at hlbl; cases hlbl
  · intro B _ hlbl
    dsimp only [resetForestFrom] at hlbl
    by_cases h : isExposedPos mate y (B.base dflt) = true
    · rw [ite_eq_left h] at hlbl; cases hlbl
    · rw [ite_eq_right h] at hlbl; cases hlbl
  · intro B_F hBF hlbl
    dsimp only [resetForestFrom] at hlbl ⊢
    cases hmat : mate (B_F.base dflt) with
    | none =>
      left
      refine ⟨rfl, ?_⟩
      by_contra hne
      have hpos : 0 < y (B_F.base dflt) :=
        lt_of_le_of_ne (hc.dualFeasible.1 _) (Ne.symm hne)
      have ht : isExposedPos mate y (B_F.base dflt) = true :=
        isExposedPos_eq_true_iff.mpr ⟨hmat, hpos⟩
      rw [ite_eq_left ht] at hlbl; cases hlbl
    | some v =>
      right
      obtain ⟨B_F', hBF', _, hv_base⟩ := hc.mate_base_eq_other_base hBF hmat
      have hB'_mat : mate (B_F'.base dflt) = some (B_F.base dflt) := by
        rw [← hv_base]; exact (hc.matching _ _ hmat).2
      refine ⟨B_F', hBF', ?_, by rw [← hv_base]⟩
      rw [ite_eq_right]
      intro ht
      have hnone := (isExposedPos_eq_true_iff.mp ht).1
      rw [hB'_mat] at hnone; cases hnone

/-- `resetForest` preserves `ForestValid`. -/
theorem resetForest_valid {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) : ForestValid G dflt (resetForest st) :=
  resetForestFrom_valid hv.core

/-- Initial vertex dual potential `y₀(u) = max (0, max_v G.w u v)`. -/
@[expose] noncomputable def initDualY {N : ℕ} (G : WeightedGraph N) (u : Fin N) : ℝ :=
  (List.finRange N).foldl (fun acc v => max acc (G.w u v)) 0

/-- `initDualY G u` is always nonnegative. -/
theorem initDualY_nonneg {N : ℕ} (G : WeightedGraph N) (u : Fin N) : 0 ≤ initDualY G u := by
  unfold initDualY
  have haux : ∀ (l : List (Fin N)) (b : ℝ), 0 ≤ b →
      0 ≤ l.foldl (fun acc v => max acc (G.w u v)) b := by
    intro l
    induction l with
    | nil => intro b hb; exact hb
    | cons a rest ih =>
      intro b hb
      simp only [List.foldl_cons]
      exact ih (max b (G.w u a)) (le_max_of_le_left hb)
  exact haux (List.finRange N) 0 le_rfl

/-- `G.w u v ≤ initDualY G u` for every `u, v : Fin N`. -/
theorem le_initDualY {N : ℕ} (G : WeightedGraph N) (u v : Fin N) : G.w u v ≤ initDualY G u := by
  unfold initDualY
  have hmono : ∀ (l : List (Fin N)) (b : ℝ), b ≤ l.foldl (fun acc w => max acc (G.w u w)) b := by
    intro l
    induction l with
    | nil => intro _; exact le_rfl
    | cons a rest ih =>
      intro b
      simp only [List.foldl_cons]
      exact le_trans (le_max_left b (G.w u a)) (ih (max b (G.w u a)))
  have haux : ∀ (l : List (Fin N)) (b : ℝ), v ∈ l →
      G.w u v ≤ l.foldl (fun acc w => max acc (G.w u w)) b := by
    intro l
    induction l with
    | nil => intro _ hv; cases hv
    | cons a rest ih =>
      intro b hv
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hv with rfl | hr
      · exact le_trans (le_max_right b (G.w u v)) (hmono rest _)
      · exact ih (max b (G.w u a)) hr
  exact haux (List.finRange N) 0 (List.mem_finRange v)

/-- Initial primal-dual state: empty matching, singleton leaf blossoms, `y = initDualY G`,
and exposed positive-dual vertices labeled `.even`. -/
@[expose] noncomputable def initState {N : ℕ} (G : WeightedGraph N) : BlossomState N :=
  resetForestFrom (emptyMatching N) (initDualY G) ((List.finRange N).map BlossomTree.leaf)

/-- `initState G` satisfies `ForestValid`. -/
theorem initState_valid {N : ℕ} (G : WeightedGraph N) (dflt : Fin N) :
    ForestValid G dflt (initState G) := by
  unfold initState
  apply resetForestFrom_valid
  have hduals_nil :
      BlossomTree.forestOddDuals ((List.finRange N).map BlossomTree.leaf) = [] :=
    BlossomTree.forestOddDuals_map_leaf _
  refine
    { matching := isMatching_emptyMatching N
      dualFeasible := ?_
      matchedTight := fun u v h => by simp at h
      rootsValid := ?_
      rootsMatches := ?_
      rootsTight := ?_
      rootsDisj := ?_
      rootsCover := ?_ }
  · refine ⟨initDualY_nonneg G, fun bz hbz => (by rw [hduals_nil] at hbz; cases hbz),
      fun u v _ => ?_⟩
    rw [hduals_nil, edgeDual_nil]
    have h1 := le_initDualY G u v
    have h2 := initDualY_nonneg G v
    linarith
  · intro B hB; rw [List.mem_map] at hB; obtain ⟨v, _, rfl⟩ := hB; exact BlossomTree.valid_leaf v
  · intro B hB; rw [List.mem_map] at hB; obtain ⟨v, _, rfl⟩ := hB
    exact BlossomTree.matches_leaf _ _ v
  · intro B hB; rw [List.mem_map] at hB; obtain ⟨v, _, rfl⟩ := hB
    exact BlossomTree.tight_leaf _ _ _ v
  · intro i j hi hj hne
    simp only [List.getElem_map, List.getElem_finRange, BlossomTree.verts_leaf,
      Finset.disjoint_singleton]
    intro hEq
    exact hne (congrArg Fin.val hEq)
  · intro u
    refine ⟨.leaf u, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩, ?_⟩
    simp

/-! ### `replaceRoot` lemmas -/

/-- `replaceRoot` preserves list length. -/
theorem replaceRoot_length {N : ℕ} (dflt : Fin N) (old newB : BlossomTree N)
    (roots : List (BlossomTree N)) :
    (replaceRoot dflt old newB roots).length = roots.length := by
  induction roots with
  | nil => rfl
  | cons B rest ih =>
    simp only [replaceRoot]
    split_ifs <;> simp [ih]

/-- Full structural specification of `replaceRoot` when `old ∈ roots` has a unique base. -/
theorem replaceRoot_spec {N : ℕ} {dflt : Fin N} {old newB : BlossomTree N} :
    ∀ {roots : List (BlossomTree N)},
      old ∈ roots →
      (∀ B ∈ roots, B.base dflt = old.base dflt → B = old) →
      roots.Nodup →
      (∀ B ∈ replaceRoot dflt old newB roots, B = newB ∨ (B ∈ roots ∧ B ≠ old)) ∧
      newB ∈ replaceRoot dflt old newB roots ∧
      (∀ B ∈ roots, B ≠ old → B ∈ replaceRoot dflt old newB roots) ∧
      (∀ (i : ℕ) (hi : i < roots.length),
        ((replaceRoot dflt old newB roots)[i]'(by rw [replaceRoot_length]; exact hi)) =
          if (roots[i]'hi).base dflt = old.base dflt then newB else roots[i]'hi) ∧
      (newB.oddDuals.Perm old.oddDuals →
        (BlossomTree.forestOddDuals (replaceRoot dflt old newB roots)).Perm
          (BlossomTree.forestOddDuals roots)) := by
  intro roots
  induction roots with
  | nil => intro h; cases h
  | cons B rest ih =>
    intro hmem huniq hnodup
    obtain ⟨hB_nmem, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    by_cases hbase : B.base dflt = old.base dflt
    · have hBeq : B = old := huniq B List.mem_cons_self hbase
      subst hBeq
      have hrep : replaceRoot dflt B newB (B :: rest) = newB :: rest := by
        simp [replaceRoot]
      simp only [hrep]
      refine ⟨?_, List.mem_cons_self, ?_, ?_, ?_⟩
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hr
        · exact Or.inl rfl
        · exact Or.inr ⟨List.mem_cons_of_mem B hr, fun h => hB_nmem (h ▸ hr)⟩
      · intro X hX hne
        rcases List.mem_cons.mp hX with rfl | hr
        · exact absurd rfl hne
        · exact List.mem_cons_of_mem newB hr
      · intro i hi
        cases i with
        | zero => simp
        | succ i' =>
          have hne_base : (rest[i']'(by simp at hi; omega)).base dflt ≠ B.base dflt := by
            intro hEq
            have h1 := huniq _ (List.mem_cons_of_mem B (List.getElem_mem _)) hEq
            exact hB_nmem (h1 ▸ List.getElem_mem _)
          simp [hne_base]
      · intro hp
        rw [BlossomTree.forestOddDuals_cons, BlossomTree.forestOddDuals_cons]
        exact hp.append (List.Perm.refl _)
    · have hBne : B ≠ old := fun h => hbase (by rw [h])
      have hold_rest : old ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hBne
        · exact hr
      have huniq_rest : ∀ X ∈ rest, X.base dflt = old.base dflt → X = old :=
        fun X hX => huniq X (List.mem_cons_of_mem B hX)
      obtain ⟨hsub, hnew_in, hkeep, hget, hperm⟩ := ih hold_rest huniq_rest hrest_nodup
      have hrep : replaceRoot dflt old newB (B :: rest) = B :: replaceRoot dflt old newB rest := by
        simp [replaceRoot, hbase]
      simp only [hrep]
      refine ⟨?_, List.mem_cons_of_mem B hnew_in, ?_, ?_, ?_⟩
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hr
        · exact Or.inr ⟨List.mem_cons_self, hBne⟩
        · rcases hsub X hr with rfl | ⟨hXr, hXne⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨List.mem_cons_of_mem B hXr, hXne⟩
      · intro X hX hne
        rcases List.mem_cons.mp hX with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem B (hkeep X hr hne)
      · intro i hi
        cases i with
        | zero => simp [hbase]
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact hget i' (by simp at hi; omega)
      · intro hp
        rw [BlossomTree.forestOddDuals_cons, BlossomTree.forestOddDuals_cons]
        exact (List.Perm.refl _).append (hperm hp)

/-- Replacing a root `old` by `newB` with the same vertex set and permuted odd duals preserves
`CoreValid` when `mate'` is valid, tight, matches `newB`, and matches every other root. -/
theorem coreValid_replaceRoot {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {mate mate' : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)}
    {old newB : BlossomTree N}
    (hc : CoreValid G dflt mate y roots)
    (hold : old ∈ roots)
    (hverts : newB.verts = old.verts)
    (hduals : newB.oddDuals.Perm old.oddDuals)
    (hval : newB.Valid)
    (hmat : newB.Matches mate' dflt)
    (htight : newB.Tight G y (BlossomTree.forestOddDuals roots))
    (hm' : IsMatching mate')
    (hother_mat : ∀ B ∈ roots, B ≠ old → B.Matches mate' dflt)
    (hmtight : ∀ a b, mate' a = some b →
      G.w a b = edgeDual y (BlossomTree.forestOddDuals roots) a b) :
    CoreValid G dflt mate' y (replaceRoot dflt old newB roots) ∧
    (BlossomTree.forestOddDuals (replaceRoot dflt old newB roots)).Perm
      (BlossomTree.forestOddDuals roots) := by
  have huniq : ∀ B ∈ roots, B.base dflt = old.base dflt → B = old :=
    fun B hB hb => hc.eq_of_base_eq hB hold hb
  obtain ⟨hsub, hnew_in, hkeep, hget, hperm_fn⟩ := replaceRoot_spec hold huniq hc.roots_nodup
  have hperm : (BlossomTree.forestOddDuals (replaceRoot dflt old newB roots)).Perm
      (BlossomTree.forestOddDuals roots) := hperm_fn hduals
  refine ⟨?_, hperm⟩
  refine
    { matching := hm'
      dualFeasible := isDualFeasible_of_perm hperm.symm hc.dualFeasible
      matchedTight := fun a b hab => by
        rw [edgeDual_eq_of_perm hperm a b]; exact hmtight a b hab
      rootsValid := fun B hB => by
        rcases hsub B hB with rfl | ⟨hBr, _⟩
        · exact hval
        · exact hc.rootsValid B hBr
      rootsMatches := fun B hB => by
        rcases hsub B hB with rfl | ⟨hBr, hne⟩
        · exact hmat
        · exact hother_mat B hBr hne
      rootsTight := fun B hB => by
        apply tight_of_perm hperm.symm
        rcases hsub B hB with rfl | ⟨hBr, _⟩
        · exact htight
        · exact hc.rootsTight B hBr
      rootsDisj := fun i j hi hj hne => by
        have hi' : i < roots.length := by rw [replaceRoot_length] at hi; exact hi
        have hj' : j < roots.length := by rw [replaceRoot_length] at hj; exact hj
        rw [hget i hi', hget j hj']
        have hvi : (if (roots[i]'hi').base dflt = old.base dflt then newB
            else roots[i]'hi').verts = (roots[i]'hi').verts := by
          split_ifs with h
          · rw [hverts, huniq _ (List.getElem_mem hi') h]
          · rfl
        have hvj : (if (roots[j]'hj').base dflt = old.base dflt then newB
            else roots[j]'hj').verts = (roots[j]'hj').verts := by
          split_ifs with h
          · rw [hverts, huniq _ (List.getElem_mem hj') h]
          · rfl
        rw [hvi, hvj]
        exact hc.rootsDisj i j hi' hj' hne
      rootsCover := fun u => by
        obtain ⟨B, hB, huB⟩ := hc.rootsCover u
        by_cases hBo : B = old
        · subst hBo; exact ⟨newB, hnew_in, hverts.symm ▸ huB⟩
        · exact ⟨B, hkeep B hB hBo, huB⟩ }

end Papers.arxiv_2112_10199
