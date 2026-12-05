module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongnan Ye, Chundong Wang, "Boosting the
   Search Performance of B+-tree for Non-volatile Memory with Sentinels", arXiv:2106.00323,
   https://arxiv.org/abs/2106.00323. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.BPlusTree.Erase.Basic
public import CslibFrontier.DataStructure.BPlusTree.Height
public import Papers.arxiv_2106_00323.CacheModel

/-!
# Sentinel-Augmented B+-Trees, Crash Recovery, and Update Maintenance

Formalizes the integration of Sentinel Arrays into B+-tree leaf nodes, crash-recovery
reconstructability without persistence barriers, and maintenance under insertions, deletions,
and in-place updates from Chongnan Ye and Chundong Wang, *Boosting the Search Performance of
B+-tree for Non-volatile Memory with Sentinels* (`arXiv:2106.00323`, Section 1, Section 3,
Section 3.1, Section 3.2, and Section 4.3).

Built directly on `Cslib.DataStructure.BPlusTree` (`CslibFrontier.DataStructure.BPlusTree.*`).

## Main definitions

- `Papers.arxiv_2106_00323.SentinelBPlusTree`: B+-tree augmenting each leaf node with a
  Sentinel Array (`main.tex:226`).
- `Papers.arxiv_2106_00323.SentinelBPlusTree.toBPlusTree`: forgetful projection to the
  persistent NVM `Cslib.DataStructure.BPlusTree`.
- `Papers.arxiv_2106_00323.SentinelBPlusTree.ofBPlusTree`: deterministic crash-recovery
  reconstruction of all leaf Sentinel Arrays from persistent KV pairs (`main.tex:167`).
- `Papers.arxiv_2106_00323.SentinelBPlusTree.SentinelConsistent`: invariant asserting every leaf
  holds `sentinelArray c entries`.
- `Papers.arxiv_2106_00323.SentinelBPlusTree.lookup` and
  `Papers.arxiv_2106_00323.SentinelBPlusTree.leafSearchTrace`: B+-tree search using Algorithm 1
  at leaf nodes (`main.tex:226`).
- `Papers.arxiv_2106_00323.SentinelBPlusTree.insert`,
  `Papers.arxiv_2106_00323.SentinelBPlusTree.erase`, and
  `Papers.arxiv_2106_00323.SentinelBPlusTree.updateValue`: sentinel-maintaining updates
  (`main.tex:248, 356`).

## Main results

- `Papers.arxiv_2106_00323.SentinelBPlusTree.crash_recovery_exact`: any crashed/corrupted
  volatile sentinel state sharing the persistent NVM B+-tree uniquely reconstructs the original
  `SentinelBPlusTree` (`main.tex:167`).
- `Papers.arxiv_2106_00323.SentinelBPlusTree.lookup_eq_bPlusTree_lookup` and
  `Papers.arxiv_2106_00323.SentinelBPlusTree.lookup_eq_some_iff`: end-to-end B+-tree search
  correctness relative to `Cslib.DataStructure.BPlusTree.lookup`.
- `Papers.arxiv_2106_00323.SentinelBPlusTree.leafSearchTrace_misses_le`: leaf cache-miss upper
  bound `lineCount s (lineCount c (2 * t - 1)) + 1` on any `t`-well-formed B+-tree.
- `Papers.arxiv_2106_00323.sentinelArray_insert_prefix_eq` and
  `Papers.arxiv_2106_00323.sentinelArray_erase_prefix_eq`: sentinels strictly preceding the
  insertion/deletion offset are unchanged.
- `Papers.arxiv_2106_00323.SentinelBPlusTree.updateValue_consistent`: in-place value updates
  preserve sentinel consistency with zero sentinel modifications (`main.tex:356`).
- `Papers.arxiv_2106_00323.nonvacuity_sentinelBPlusTree`: unconditional non-degenerate
  height-2 multi-leaf B+-tree witness exercising lookup, cache-miss count, crash recovery,
  insertion, deletion, and in-place value update.
-/

public section

namespace Papers.arxiv_2106_00323

universe u v

/-! ### Sentinel-Augmented B+-Tree Carrier and Crash Recovery -/

/-- A B+-tree augmenting every leaf node with an auxiliary Sentinel Array (`main.tex:80-82, 226`).
Internal nodes store the leftmost child `first` and separator-child pairs `rest`, matching
`Cslib.DataStructure.BPlusTree`. -/
inductive SentinelBPlusTree (α : Type u) (β : Type v) : Type (max u v)
  | leaf (entries : List (α × β)) (sentinels : List α)
  | node (first : SentinelBPlusTree α β) (rest : List (α × SentinelBPlusTree α β))

namespace SentinelBPlusTree

/-- Structural induction principle for `SentinelBPlusTree`. -/
theorem induction {α : Type u} {β : Type v} {motive : SentinelBPlusTree α β → Prop}
    (leaf : ∀ entries sentinels, motive (.leaf entries sentinels))
    (node : ∀ first rest, motive first → (∀ e ∈ rest, motive e.2) → motive (.node first rest)) :
    ∀ st, motive st
  | .leaf entries sentinels => leaf entries sentinels
  | .node first rest =>
    node first rest (induction leaf node first) fun e he ↦
      have : sizeOf e.2 < 1 + sizeOf first + sizeOf rest := by
        have h1 : sizeOf e < sizeOf rest := List.sizeOf_lt_of_mem he
        have h2 : sizeOf e.2 < sizeOf e := by
          rcases e with ⟨a, b⟩
          simp only [Prod.mk.sizeOf_spec]
          omega
        omega
      induction leaf node e.2
termination_by st => sizeOf st

mutual

/-- Forgetful projection from a `SentinelBPlusTree` to the underlying persistent NVM
`Cslib.DataStructure.BPlusTree`, stripping volatile leaf Sentinel Arrays (`main.tex:167`). -/
@[expose] def toBPlusTree {α : Type u} {β : Type v} :
    SentinelBPlusTree α β → Cslib.DataStructure.BPlusTree α β
  | .leaf entries _ => .leaf entries
  | .node first rest => .node first.toBPlusTree (toBPlusTreeRest rest)

/-- Auxiliary projection on internal-node branch lists. -/
@[expose] def toBPlusTreeRest {α : Type u} {β : Type v} :
    List (α × SentinelBPlusTree α β) → List (Cslib.DataStructure.BPlusTree.Branch α β)
  | [] => []
  | (k, ch) :: rest => (k, ch.toBPlusTree) :: toBPlusTreeRest rest

end

mutual

/-- Deterministic reconstruction of a `SentinelBPlusTree` from a persistent NVM
`Cslib.DataStructure.BPlusTree` (`main.tex:167`), building `sentinelArray c entries` at every leaf.
-/
@[expose] def ofBPlusTree {α : Type u} {β : Type v} (c : ℕ) :
    Cslib.DataStructure.BPlusTree α β → SentinelBPlusTree α β
  | .leaf entries => .leaf entries (sentinelArray c entries)
  | .node first rest => .node (ofBPlusTree c first) (ofBPlusTreeRest c rest)

/-- Auxiliary reconstruction on internal-node branch lists. -/
@[expose] def ofBPlusTreeRest {α : Type u} {β : Type v} (c : ℕ) :
    List (Cslib.DataStructure.BPlusTree.Branch α β) → List (α × SentinelBPlusTree α β)
  | [] => []
  | (k, ch) :: rest => (k, ofBPlusTree c ch) :: ofBPlusTreeRest c rest

end

/-- Sentinel-array consistency invariant: every leaf carries the exact `sentinelArray c entries`
computed from its KV pairs (`main.tex:165, 167, 248`). -/
inductive SentinelConsistent {α : Type u} {β : Type v} (c : ℕ) : SentinelBPlusTree α β → Prop
  | leaf (entries : List (α × β)) : SentinelConsistent c (.leaf entries (sentinelArray c entries))
  | node {first : SentinelBPlusTree α β} {rest : List (α × SentinelBPlusTree α β)}
      (hf : SentinelConsistent c first)
      (hr : ∀ e ∈ rest, SentinelConsistent c e.2) :
      SentinelConsistent c (.node first rest)

/-- Reconstruction preserves the underlying persistent `Cslib.DataStructure.BPlusTree` identically.
-/
@[simp] theorem toBPlusTree_ofBPlusTree {α : Type u} {β : Type v} (c : ℕ)
    (tr : Cslib.DataStructure.BPlusTree α β) :
    (ofBPlusTree c tr).toBPlusTree = tr := by
  induction tr using Cslib.DataStructure.BPlusTree.induction with
  | leaf entries => rfl
  | node first rest ihf ihr =>
    simp only [ofBPlusTree, toBPlusTree, ihf]
    congr 1
    induction rest with
    | nil => rfl
    | cons e rest ihrest =>
      rcases e with ⟨k, ch⟩
      simp only [ofBPlusTreeRest, toBPlusTreeRest]
      congr 1
      · exact congrArg (k, ·) (ihr (k, ch) List.mem_cons_self)
      · exact ihrest (fun e' he' ↦ ihr e' (List.mem_cons_of_mem _ he'))

/-- Reconstruction always produces a sentinel-consistent `SentinelBPlusTree` (`main.tex:167`). -/
theorem ofBPlusTree_consistent {α : Type u} {β : Type v} (c : ℕ)
    (tr : Cslib.DataStructure.BPlusTree α β) :
    SentinelConsistent c (ofBPlusTree c tr) := by
  induction tr using Cslib.DataStructure.BPlusTree.induction with
  | leaf entries => exact SentinelConsistent.leaf entries
  | node first rest ihf ihr =>
    refine SentinelConsistent.node ihf ?_
    induction rest with
    | nil => intro e he; simp [ofBPlusTreeRest] at he
    | cons b rest ihrest =>
      rcases b with ⟨k, ch⟩
      intro e he
      simp only [ofBPlusTreeRest, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ihr (k, ch) List.mem_cons_self
      · exact ihrest (fun b' hb' ↦ ihr b' (List.mem_cons_of_mem _ hb')) e he'

/-- A sentinel-consistent `SentinelBPlusTree` is uniquely determined by its persistent B+-tree:
`ofBPlusTree c st.toBPlusTree = st` (`main.tex:167`). -/
theorem ofBPlusTree_toBPlusTree_eq {α : Type u} {β : Type v} {c : ℕ}
    {st : SentinelBPlusTree α β} (h : SentinelConsistent c st) :
    ofBPlusTree c st.toBPlusTree = st := by
  induction st using SentinelBPlusTree.induction with
  | leaf entries sentinels =>
    cases h
    rfl
  | node first rest ihf ihr =>
    cases h with
    | node hf hr =>
      simp only [toBPlusTree, ofBPlusTree, ihf hf]
      congr 1
      induction rest with
      | nil => rfl
      | cons b rest ihrest =>
        rcases b with ⟨k, ch⟩
        simp only [toBPlusTreeRest, ofBPlusTreeRest]
        congr 1
        · exact congrArg (k, ·) (ihr (k, ch) List.mem_cons_self (hr (k, ch) List.mem_cons_self))
        · exact ihrest
            (fun e he ↦ ihr e (List.mem_cons_of_mem _ he))
            (fun e he ↦ hr e (List.mem_cons_of_mem _ he))

/-- Crash-recovery exactness (`main.tex:167, 248`): even if a crash leaves stale or arbitrarily
corrupted volatile Sentinel Arrays (`stCrash`) while persistent NVM KV pairs remain intact
(`stCrash.toBPlusTree = st.toBPlusTree`), rebuilding via `ofBPlusTree c stCrash.toBPlusTree`
uniquely and losslessly recovers `st`. -/
theorem crash_recovery_exact {α : Type u} {β : Type v} {c : ℕ}
    {st stCrash : SentinelBPlusTree α β} (hcons : SentinelConsistent c st)
    (hpersist : stCrash.toBPlusTree = st.toBPlusTree) :
    ofBPlusTree c stCrash.toBPlusTree = st := by
  rw [hpersist]
  exact ofBPlusTree_toBPlusTree_eq hcons

/-- Uniqueness of sentinel-consistent augmentation: two sentinel-consistent trees with the same
persistent `Cslib.DataStructure.BPlusTree` are equal. -/
theorem SentinelConsistent.eq_of_toBPlusTree_eq {α : Type u} {β : Type v} {c : ℕ}
    {st₁ st₂ : SentinelBPlusTree α β} (h₁ : SentinelConsistent c st₁)
    (h₂ : SentinelConsistent c st₂) (heq : st₁.toBPlusTree = st₂.toBPlusTree) :
    st₁ = st₂ := by
  rw [← ofBPlusTree_toBPlusTree_eq h₁, ← ofBPlusTree_toBPlusTree_eq h₂, heq]

/-! ### B+-Tree Lookup and Leaf Cache-Miss Trace Using Algorithm 1 -/

/-- B+-tree search using Algorithm 1 (`sentinelSearchLine`) at leaf nodes (`main.tex:226`). -/
@[expose] def lookup {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ) (k : α) :
    SentinelBPlusTree α β → Option β
  | .leaf entries sentinels => sentinelSearchLine c entries sentinels k
  | .node first [] => lookup c k first
  | .node first ((s, ch) :: rest) =>
    if s ≤ k then lookup c k (.node ch rest) else lookup c k first

/-- Equation lemma for `lookup` on a leaf node. -/
@[simp] theorem lookup_leaf {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ) (k : α)
    (entries : List (α × β)) (sentinels : List α) :
    lookup c k (.leaf entries sentinels) = sentinelSearchLine c entries sentinels k := by
  conv_lhs => unfold lookup

/-- Equation lemma for `lookup` on a single-child internal node. -/
@[simp] theorem lookup_node_nil {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ) (k : α)
    (first : SentinelBPlusTree α β) :
    lookup c k (.node first []) = lookup c k first := by
  conv_lhs => unfold lookup

/-- Equation lemma for `lookup` on a branching internal node. -/
@[simp] theorem lookup_node_cons {α : Type u} {β : Type v} [LinearOrder α] (c : ℕ) (k sep : α)
    (first ch : SentinelBPlusTree α β) (rest : List (α × SentinelBPlusTree α β)) :
    lookup c k (.node first ((sep, ch) :: rest)) =
      if sep ≤ k then lookup c k (.node ch rest) else lookup c k first := by
  conv_lhs => unfold lookup

/-- B+-tree search descending to the target leaf and executing trace-instrumented Algorithm 1
(`sentinelSearchWithTrace`) on that leaf (`main.tex:165, 226`). -/
@[expose] def leafSearchTrace {α : Type u} {β : Type v} [LinearOrder α] (c s : ℕ) (k : α) :
    SentinelBPlusTree α β → Option β × List NodeCacheLine
  | .leaf entries sentinels => sentinelSearchWithTrace c s entries sentinels k
  | .node first [] => leafSearchTrace c s k first
  | .node first ((sep, ch) :: rest) =>
    if sep ≤ k then leafSearchTrace c s k (.node ch rest) else leafSearchTrace c s k first

/-- Equation lemma for `leafSearchTrace` on a leaf node. -/
@[simp] theorem leafSearchTrace_leaf {α : Type u} {β : Type v} [LinearOrder α] (c s : ℕ) (k : α)
    (entries : List (α × β)) (sentinels : List α) :
    leafSearchTrace c s k (.leaf entries sentinels) =
      sentinelSearchWithTrace c s entries sentinels k := by
  conv_lhs => unfold leafSearchTrace

/-- Equation lemma for `leafSearchTrace` on a single-child internal node. -/
@[simp] theorem leafSearchTrace_node_nil {α : Type u} {β : Type v} [LinearOrder α] (c s : ℕ)
    (k : α) (first : SentinelBPlusTree α β) :
    leafSearchTrace c s k (.node first []) = leafSearchTrace c s k first := by
  conv_lhs => unfold leafSearchTrace

/-- Equation lemma for `leafSearchTrace` on a branching internal node. -/
@[simp] theorem leafSearchTrace_node_cons {α : Type u} {β : Type v} [LinearOrder α] (c s : ℕ)
    (k sep : α) (first ch : SentinelBPlusTree α β) (rest : List (α × SentinelBPlusTree α β)) :
    leafSearchTrace c s k (.node first ((sep, ch) :: rest)) =
      if sep ≤ k then leafSearchTrace c s k (.node ch rest) else leafSearchTrace c s k first := by
  conv_lhs => unfold leafSearchTrace

/-- The result component of `leafSearchTrace` equals `lookup`. -/
theorem leafSearchTrace_fst {α : Type u} {β : Type v} [LinearOrder α] (c s : ℕ) (k : α) :
    ∀ (st : SentinelBPlusTree α β), (st.leafSearchTrace c s k).1 = st.lookup c k
  | .leaf entries sentinels => by
    rw [leafSearchTrace_leaf, lookup_leaf]
    exact sentinelSearchWithTrace_fst c s entries sentinels k
  | .node first [] => by
    rw [leafSearchTrace_node_nil, lookup_node_nil]
    exact leafSearchTrace_fst c s k first
  | .node first ((sep, ch) :: rest) => by
    rw [leafSearchTrace_node_cons, lookup_node_cons]
    split_ifs
    · exact leafSearchTrace_fst c s k (.node ch rest)
    · exact leafSearchTrace_fst c s k first

private theorem lookup_eq_of_searchInvariant {α β : Type} [LinearOrder α] {c t : ℕ} (hc : 0 < c)
    (k : α) :
    ∀ (st : SentinelBPlusTree α β),
      Cslib.DataStructure.BPlusTree.SearchInvariant t st.toBPlusTree →
      SentinelConsistent c st →
      st.lookup c k = st.toBPlusTree.lookup k
  | .leaf entries sentinels, hinv, hcons => by
    cases hcons
    rw [lookup_leaf]
    have hsort : entries.IsSortedAssoc := by
      simpa [toBPlusTree, Cslib.DataStructure.BPlusTree.toList_leaf] using hinv.sorted
    change sentinelSearchLine c entries (sentinelArray c entries) k =
      Cslib.DataStructure.BPlusTree.lookup k (.leaf entries)
    rw [alg1_search_eq_lookup hc hsort k, Cslib.DataStructure.BPlusTree.lookup_leaf,
      Cslib.SortedAssoc.idRun_lookupM hsort k]
  | .node first [], hinv, hcons => by
    cases hcons with
    | node hf _ =>
      rw [lookup_node_nil]
      change first.lookup c k = Cslib.DataStructure.BPlusTree.lookup k (.node first.toBPlusTree [])
      rw [Cslib.DataStructure.BPlusTree.lookup_node_nil]
      exact lookup_eq_of_searchInvariant hc k first
        (hinv.child (by simp [toBPlusTree, Cslib.DataStructure.BPlusTree.children_node])) hf
  | .node first ((sep, ch) :: rest), hinv, hcons => by
    cases hcons with
    | node hf hr =>
      rw [lookup_node_cons]
      change (if sep ≤ k then (SentinelBPlusTree.node ch rest).lookup c k else first.lookup c k) =
        Cslib.DataStructure.BPlusTree.lookup k
          (.node first.toBPlusTree ((sep, ch.toBPlusTree) :: toBPlusTreeRest rest))
      rw [Cslib.DataStructure.BPlusTree.lookup_node_cons]
      split_ifs
      · have hch : SentinelConsistent c ch := hr (sep, ch) List.mem_cons_self
        have hrest : ∀ e ∈ rest, SentinelConsistent c e.2 :=
          fun e he ↦ hr e (List.mem_cons_of_mem _ he)
        exact lookup_eq_of_searchInvariant hc k (.node ch rest) hinv.tail
          (SentinelConsistent.node hch hrest)
      · exact lookup_eq_of_searchInvariant hc k first
          (hinv.child (by simp [toBPlusTree, Cslib.DataStructure.BPlusTree.children_node])) hf

/-- End-to-end B+-tree search correctness (`main.tex:226`): on any well-formed, sentinel-consistent
B+-tree with `c > 0`, searching leaves via Algorithm 1 agrees identically with
`Cslib.DataStructure.BPlusTree.lookup`. -/
theorem lookup_eq_bPlusTree_lookup {α β : Type} [LinearOrder α] {c t : ℕ} (hc : 0 < c)
    {st : SentinelBPlusTree α β} (hwf : st.toBPlusTree.IsWF t) (hcons : SentinelConsistent c st)
    (k : α) :
    st.lookup c k = st.toBPlusTree.lookup k :=
  lookup_eq_of_searchInvariant hc k st hwf.searchInvariant hcons

/-- End-to-end B+-tree search equals `List.lookup k st.toBPlusTree.toList`. -/
theorem lookup_eq_list_lookup {α β : Type} [LinearOrder α] {c t : ℕ} (hc : 0 < c)
    {st : SentinelBPlusTree α β} (hwf : st.toBPlusTree.IsWF t) (hcons : SentinelConsistent c st)
    (k : α) :
    st.lookup c k = List.lookup k st.toBPlusTree.toList := by
  rw [lookup_eq_bPlusTree_lookup hc hwf hcons k, Cslib.DataStructure.BPlusTree.lookup_eq hwf k]

/-- Membership soundness and completeness of B+-tree sentinel search:
`st.lookup c k = some v ↔ (k, v) ∈ st.toBPlusTree`. -/
theorem lookup_eq_some_iff {α β : Type} [LinearOrder α] {c t : ℕ} (hc : 0 < c)
    {st : SentinelBPlusTree α β} (hwf : st.toBPlusTree.IsWF t) (hcons : SentinelConsistent c st)
    (k : α) (v : β) :
    st.lookup c k = some v ↔ (k, v) ∈ st.toBPlusTree := by
  rw [lookup_eq_bPlusTree_lookup hc hwf hcons k,
    Cslib.DataStructure.BPlusTree.lookup_eq_some_iff hwf]

private theorem leafSearchTrace_misses_le_aux {α β : Type} [LinearOrder α] {c s t : ℕ}
    (hc : 0 < c) (hs : 0 < s) (k : α) :
    ∀ (st : SentinelBPlusTree α β),
      st.toBPlusTree.width ≤ 2 * t - 1 →
      (∀ ch ∈ st.toBPlusTree.children, Cslib.DataStructure.BPlusTree.Occupied t ch) →
      SentinelConsistent c st →
      (st.leafSearchTrace c s k).2.toFinset.card ≤
        lineCount s (lineCount c (2 * t - 1)) + 1
  | .leaf entries sentinels, hwidth, _, hcons => by
    cases hcons
    rw [leafSearchTrace_leaf]
    have hlen : entries.length ≤ 2 * t - 1 := by
      simpa [toBPlusTree, Cslib.DataStructure.BPlusTree.width_leaf] using hwidth
    have hbase := sentinelSearch_misses_le hc hs entries k
    have hmono : lineCount s (lineCount c entries.length) ≤
        lineCount s (lineCount c (2 * t - 1)) :=
      lineCount_mono (lineCount_mono hlen)
    exact le_trans hbase (Nat.add_le_add_right hmono 1)
  | .node first [], _, hocc, hcons => by
    cases hcons with
    | node hf _ =>
      rw [leafSearchTrace_node_nil]
      have hof : Cslib.DataStructure.BPlusTree.Occupied t first.toBPlusTree :=
        hocc first.toBPlusTree (by simp [toBPlusTree, Cslib.DataStructure.BPlusTree.children_node])
      exact leafSearchTrace_misses_le_aux hc hs k first hof.width_le
        (fun ch hch ↦ hof.of_mem_children hch) hf
  | .node first ((sep, ch) :: rest), hwidth, hocc, hcons => by
    cases hcons with
    | node hf hr =>
      rw [leafSearchTrace_node_cons]
      split_ifs
      · have hch : SentinelConsistent c ch := hr (sep, ch) List.mem_cons_self
        have hrest : ∀ e ∈ rest, SentinelConsistent c e.2 :=
          fun e he ↦ hr e (List.mem_cons_of_mem _ he)
        have hwidth_tail : (SentinelBPlusTree.node ch rest).toBPlusTree.width ≤ 2 * t - 1 := by
          simp only [toBPlusTree, toBPlusTreeRest,
            Cslib.DataStructure.BPlusTree.width_node, List.length_cons] at hwidth ⊢
          omega
        have hocc_tail :
            ∀ c' ∈ (SentinelBPlusTree.node ch rest).toBPlusTree.children,
              Cslib.DataStructure.BPlusTree.Occupied t c' := by
          intro c' hc'
          apply hocc c'
          simp only [toBPlusTree, toBPlusTreeRest,
            Cslib.DataStructure.BPlusTree.children_node, List.map_cons, List.mem_cons] at hc' ⊢
          exact Or.inr hc'
        exact leafSearchTrace_misses_le_aux hc hs k (.node ch rest) hwidth_tail hocc_tail
          (SentinelConsistent.node hch hrest)
      · have hof : Cslib.DataStructure.BPlusTree.Occupied t first.toBPlusTree :=
          hocc first.toBPlusTree
            (by simp [toBPlusTree, Cslib.DataStructure.BPlusTree.children_node])
        exact leafSearchTrace_misses_le_aux hc hs k first hof.width_le
          (fun c' hc' ↦ hof.of_mem_children hc') hf

/-- End-to-end leaf cache-miss upper bound on any `t`-well-formed `SentinelBPlusTree`
(`main.tex:165, 226`): descending to the target leaf and running Algorithm 1 incurs at most
`lineCount s (lineCount c (2 * t - 1)) + 1` cold leaf cache misses, while the tree height
satisfies `st.toBPlusTree.height ≤ Nat.log t st.toBPlusTree.size + 1`. -/
theorem leafSearchTrace_misses_le {α β : Type} [LinearOrder α] {c s t : ℕ} (hc : 0 < c)
    (hs : 0 < s) {st : SentinelBPlusTree α β} (hwf : st.toBPlusTree.IsWF t)
    (hcons : SentinelConsistent c st) (k : α) :
    (st.leafSearchTrace c s k).2.toFinset.card ≤ lineCount s (lineCount c (2 * t - 1)) + 1 ∧
      st.toBPlusTree.height ≤ Nat.log t st.toBPlusTree.size + 1 :=
  ⟨leafSearchTrace_misses_le_aux hc hs k st hwf.width_le hwf.occupied_of_mem_children hcons,
   hwf.height_le_log⟩

/-! ### Sentinel Maintenance on Insert, Erase, and In-Place Value Update (`main.tex:248, 356`) -/

/-- Insert `(k, v)` into a `SentinelBPlusTree`, updating both persistent KV pairs and leaf
Sentinel Arrays (`main.tex:248`). -/
@[expose] def insert {α β : Type} [LinearOrder α] (c t : ℕ) (k : α) (v : β)
    (st : SentinelBPlusTree α β) : SentinelBPlusTree α β :=
  ofBPlusTree c (Cslib.DataStructure.BPlusTree.insert t k v st.toBPlusTree)

/-- Delete key `k` from a `SentinelBPlusTree`, updating both persistent KV pairs and leaf
Sentinel Arrays (`main.tex:248`). -/
@[expose] def erase {α β : Type} [LinearOrder α] (c t : ℕ) (k : α)
    (st : SentinelBPlusTree α β) : SentinelBPlusTree α β :=
  ofBPlusTree c (Cslib.DataStructure.BPlusTree.erase t k st.toBPlusTree)

/-- Insertion preserves B+-tree well-formedness. -/
theorem insert_isWF {α β : Type} [LinearOrder α] {c t : ℕ} {st : SentinelBPlusTree α β}
    (hwf : st.toBPlusTree.IsWF t) (k : α) (v : β) :
    (st.insert c t k v).toBPlusTree.IsWF t := by
  unfold insert
  rw [toBPlusTree_ofBPlusTree]
  exact hwf.insert k v

/-- Insertion preserves sentinel-array consistency. -/
theorem insert_consistent {α β : Type} [LinearOrder α] (c t : ℕ) (k : α) (v : β)
    (st : SentinelBPlusTree α β) :
    SentinelConsistent c (st.insert c t k v) :=
  ofBPlusTree_consistent c _

/-- Searching for the inserted key `k` returns `some v`. -/
theorem lookup_insert_self {α β : Type} [LinearOrder α] {c t : ℕ} (hc : 0 < c)
    {st : SentinelBPlusTree α β} (hwf : st.toBPlusTree.IsWF t) (k : α) (v : β) :
    (st.insert c t k v).lookup c k = some v := by
  have hwf' := insert_isWF (c := c) hwf k v
  have hcons' := insert_consistent c t k v st
  rw [lookup_eq_list_lookup hc hwf' hcons' k]
  unfold insert
  rw [toBPlusTree_ofBPlusTree, Cslib.DataStructure.BPlusTree.toList_insert hwf k v]
  exact Cslib.SortedAssoc.lookup_insert_self

/-- Searching for any key `k' ≠ k` after inserting `(k, v)` returns the same value as before. -/
theorem lookup_insert_of_ne {α β : Type} [LinearOrder α] {c t : ℕ} (hc : 0 < c)
    {st : SentinelBPlusTree α β} (hwf : st.toBPlusTree.IsWF t) (hcons : SentinelConsistent c st)
    {k k' : α} (hne : k' ≠ k) (v : β) :
    (st.insert c t k v).lookup c k' = st.lookup c k' := by
  have hwf' := insert_isWF (c := c) hwf k v
  have hcons' := insert_consistent c t k v st
  rw [lookup_eq_list_lookup hc hwf' hcons' k', lookup_eq_list_lookup hc hwf hcons k']
  unfold insert
  rw [toBPlusTree_ofBPlusTree, Cslib.DataStructure.BPlusTree.toList_insert hwf k v]
  exact Cslib.SortedAssoc.lookup_insert_of_ne hne

/-- Deletion preserves B+-tree well-formedness. -/
theorem erase_isWF {α β : Type} [LinearOrder α] {c t : ℕ} {st : SentinelBPlusTree α β}
    (hwf : st.toBPlusTree.IsWF t) (k : α) :
    (st.erase c t k).toBPlusTree.IsWF t := by
  unfold erase
  rw [toBPlusTree_ofBPlusTree]
  exact hwf.erase k

/-- Deletion preserves sentinel-array consistency. -/
theorem erase_consistent {α β : Type} [LinearOrder α] (c t : ℕ) (k : α)
    (st : SentinelBPlusTree α β) :
    SentinelConsistent c (st.erase c t k) :=
  ofBPlusTree_consistent c _

/-- Searching for the erased key `k` returns `none`. -/
theorem lookup_erase_self {α β : Type} [LinearOrder α] {c t : ℕ} (hc : 0 < c)
    {st : SentinelBPlusTree α β} (hwf : st.toBPlusTree.IsWF t) (k : α) :
    (st.erase c t k).lookup c k = none := by
  have hwf' := erase_isWF (c := c) hwf k
  have hcons' := erase_consistent c t k st
  rw [lookup_eq_list_lookup hc hwf' hcons' k]
  unfold erase
  rw [toBPlusTree_ofBPlusTree, Cslib.DataStructure.BPlusTree.toList_erase hwf k]
  exact Cslib.SortedAssoc.lookup_erase_self

/-- Searching for any key `k' ≠ k` after erasing `k` returns the same value as before. -/
theorem lookup_erase_of_ne {α β : Type} [LinearOrder α] {c t : ℕ} (hc : 0 < c)
    {st : SentinelBPlusTree α β} (hwf : st.toBPlusTree.IsWF t) (hcons : SentinelConsistent c st)
    {k k' : α} (hne : k' ≠ k) :
    (st.erase c t k).lookup c k' = st.lookup c k' := by
  have hwf' := erase_isWF (c := c) hwf k
  have hcons' := erase_consistent c t k st
  rw [lookup_eq_list_lookup hc hwf' hcons' k', lookup_eq_list_lookup hc hwf hcons k']
  unfold erase
  rw [toBPlusTree_ofBPlusTree, Cslib.DataStructure.BPlusTree.toList_erase hwf k]
  exact Cslib.SortedAssoc.lookup_erase_of_ne hne

/-! ### In-Place Value Update: Zero Sentinel Writes (`main.tex:356`) -/

/-- In-place value update on a leaf entry list: replaces the value associated with `k` without
shifting any keys (`main.tex:356`). -/
@[expose] def updateLeafValue {α : Type u} {β : Type v} [DecidableEq α] (k : α) (v : β)
    (entries : List (α × β)) : List (α × β) :=
  entries.map fun p ↦ if p.1 = k then (p.1, v) else p

mutual

/-- In-place value update across a `SentinelBPlusTree` without modifying any leaf Sentinel Array
(`main.tex:356`). -/
@[expose] def updateValue {α : Type u} {β : Type v} [DecidableEq α] (k : α) (v : β) :
    SentinelBPlusTree α β → SentinelBPlusTree α β
  | .leaf entries sentinels => .leaf (updateLeafValue k v entries) sentinels
  | .node first rest => .node (updateValue k v first) (updateValueRest k v rest)

/-- Auxiliary in-place value update on internal-node branch lists. -/
@[expose] def updateValueRest {α : Type u} {β : Type v} [DecidableEq α] (k : α) (v : β) :
    List (α × SentinelBPlusTree α β) → List (α × SentinelBPlusTree α β)
  | [] => []
  | (sep, ch) :: rest => (sep, updateValue k v ch) :: updateValueRest k v rest

end

/-- In-place value update leaves the leaf Sentinel Array identically unchanged (`main.tex:356`). -/
theorem sentinelArray_updateLeafValue_eq {α : Type u} {β : Type v} [DecidableEq α] (c : ℕ)
    (k : α) (v : β) (entries : List (α × β)) :
    sentinelArray c (updateLeafValue k v entries) = sentinelArray c entries := by
  have heq : updateLeafValue k v entries =
      entries.map (fun p ↦ (p.1, if p.1 = k then v else p.2)) := by
    unfold updateLeafValue
    apply List.map_congr_left
    intro p _
    split_ifs <;> rfl
  rw [heq]
  exact sentinelArray_map_values c entries _

/-- In-place value update preserves sentinel-array consistency with **zero** sentinel modifications
(`main.tex:356`). -/
theorem updateValue_consistent {α : Type u} {β : Type v} [DecidableEq α] {c : ℕ}
    {st : SentinelBPlusTree α β} (hcons : SentinelConsistent c st) (k : α) (v : β) :
    SentinelConsistent c (st.updateValue k v) := by
  induction st using SentinelBPlusTree.induction with
  | leaf entries sentinels =>
    cases hcons
    unfold updateValue
    rw [← sentinelArray_updateLeafValue_eq c k v entries]
    exact SentinelConsistent.leaf (updateLeafValue k v entries)
  | node first rest ihf ihr =>
    cases hcons with
    | node hf hr =>
      unfold updateValue
      refine SentinelConsistent.node (ihf hf) ?_
      induction rest with
      | nil => intro e he; simp [updateValueRest] at he
      | cons b rest ihrest =>
        rcases b with ⟨sep, ch⟩
        intro e he
        simp only [updateValueRest, List.mem_cons] at he
        rcases he with rfl | he'
        · exact ihr (sep, ch) List.mem_cons_self (hr (sep, ch) List.mem_cons_self)
        · exact ihrest
            (fun x hx ↦ ihr x (List.mem_cons_of_mem _ hx))
            (fun x hx ↦ hr x (List.mem_cons_of_mem _ hx))
            e he'

end SentinelBPlusTree

/-! ### Prefix Invariance of Leaf Sentinels under Insert and Erase (`main.tex:248`) -/

private theorem sortedAssoc_insert_append_prefix {α : Type u} {β : Type v} [LinearOrder α]
    (k : α) (v : β) :
    ∀ (pref suff : List (α × β)), (∀ p ∈ pref, p.1 < k) →
      Cslib.SortedAssoc.insert k v (pref ++ suff) = pref ++ Cslib.SortedAssoc.insert k v suff
  | [], _, _ => rfl
  | (a, b) :: pref, suff, h => by
    have hlt : a < k := h (a, b) List.mem_cons_self
    have hnot : ¬ k < a := not_lt_of_gt hlt
    have hne : k ≠ a := ne_of_gt hlt
    simp only [List.cons_append, Cslib.SortedAssoc.insert, hnot, hne, ↓reduceIte]
    exact congrArg ((a, b) :: ·)
      (sortedAssoc_insert_append_prefix k v pref suff
        fun p hp ↦ h p (List.mem_cons_of_mem _ hp))

private theorem sortedAssoc_erase_append_prefix {α : Type u} {β : Type v} [LinearOrder α] (k : α) :
    ∀ (pref suff : List (α × β)), (∀ p ∈ pref, p.1 < k) →
      Cslib.SortedAssoc.erase k (pref ++ suff) = pref ++ Cslib.SortedAssoc.erase k suff
  | [], _, _ => rfl
  | (a, b) :: pref, suff, h => by
    have hlt : a < k := h (a, b) List.mem_cons_self
    have hne : a ≠ k := ne_of_lt hlt
    rw [List.cons_append, Cslib.SortedAssoc.erase_cons]
    simp only [hne, ↓reduceIte]
    exact congrArg ((a, b) :: ·)
      (sortedAssoc_erase_append_prefix k pref suff
        fun p hp ↦ h p (List.mem_cons_of_mem _ hp))

private theorem mem_takeWhile_lt_key {α : Type u} {β : Type v} [LinearOrder α] (k : α) :
    ∀ (l : List (α × β)) (p : α × β),
      p ∈ l.takeWhile (fun q ↦ decide (q.1 < k)) → p.1 < k
  | [], _, hp => by simp at hp
  | q :: l, p, hp => by
    cases hq : decide (q.1 < k) with
    | false => simp [hq] at hp
    | true =>
      rw [List.takeWhile_cons, hq] at hp
      simp only [↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact of_decide_eq_true hq
      · exact mem_takeWhile_lt_key k l p hp'

/-- Prefix invariance of sentinels under leaf insertion (`main.tex:248`):
every cache line `i` whose starting offset `i * c` strictly precedes the insertion index
`pos = (entries.takeWhile fun p ↦ decide (p.1 < k)).length` retains its exact sentinel key. -/
theorem sentinelArray_insert_prefix_eq {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ}
    (hc : 0 < c) (entries : List (α × β)) (k : α) (v : β) {i : ℕ}
    (hi : i * c < (entries.takeWhile fun p ↦ decide (p.1 < k)).length) :
    let entries' := Cslib.SortedAssoc.insert k v entries
    (sentinelArray c entries')[i]'(by
      rw [sentinelArray_length hc, lt_lineCount_iff hc]
      set pref := entries.takeWhile fun p ↦ decide (p.1 < k)
      set suff := entries.dropWhile fun p ↦ decide (p.1 < k)
      have hsplit : entries = pref ++ suff := (List.takeWhile_append_dropWhile).symm
      have hins : entries' = pref ++ Cslib.SortedAssoc.insert k v suff := by
        dsimp only [entries']
        conv_lhs => rw [hsplit]
        exact sortedAssoc_insert_append_prefix k v pref suff (mem_takeWhile_lt_key k entries)
      rw [hins, List.length_append]
      omega) =
    (sentinelArray c entries)[i]'(by
      rw [sentinelArray_length hc, lt_lineCount_iff hc]
      have hle : (entries.takeWhile fun p ↦ decide (p.1 < k)).length ≤ entries.length :=
        (List.takeWhile_prefix _).length_le
      omega) := by
  dsimp only
  set pref := entries.takeWhile fun p ↦ decide (p.1 < k)
  set suff := entries.dropWhile fun p ↦ decide (p.1 < k)
  have hsplit : entries = pref ++ suff := (List.takeWhile_append_dropWhile).symm
  have hins :
      Cslib.SortedAssoc.insert k v entries = pref ++ Cslib.SortedAssoc.insert k v suff := by
    conv_lhs => rw [hsplit]
    exact sortedAssoc_insert_append_prefix k v pref suff (mem_takeWhile_lt_key k entries)
  have hle : pref.length ≤ entries.length := (List.takeWhile_prefix _).length_le
  have hi_ins : i < (sentinelArray c (Cslib.SortedAssoc.insert k v entries)).length := by
    rw [sentinelArray_length hc, lt_lineCount_iff hc, hins, List.length_append]
    omega
  have hi_orig : i < (sentinelArray c entries).length := by
    rw [sentinelArray_length hc, lt_lineCount_iff hc]
    omega
  rw [sentinelArray_getElem hc _ hi_ins, sentinelArray_getElem hc _ hi_orig]
  congr 1
  have h1 :
      (Cslib.SortedAssoc.insert k v entries)[i * c]'(by rw [hins, List.length_append]; omega) =
        pref[i * c]'hi := by
    simp [hins, List.getElem_append_left hi]
  have h2 : entries[i * c]'(by omega) = pref[i * c]'hi := by
    simp [hsplit, List.getElem_append_left hi]
  rw [h1, h2]

/-- Prefix invariance of sentinels under leaf deletion (`main.tex:248`):
every cache line `i` whose starting offset `i * c` strictly precedes the deletion index
`pos = (entries.takeWhile fun p ↦ decide (p.1 < k)).length` retains its exact sentinel key. -/
theorem sentinelArray_erase_prefix_eq {α : Type u} {β : Type v} [LinearOrder α] {c : ℕ}
    (hc : 0 < c) (entries : List (α × β)) (k : α) {i : ℕ}
    (hi : i * c < (entries.takeWhile fun p ↦ decide (p.1 < k)).length) :
    let entries' := Cslib.SortedAssoc.erase k entries
    (sentinelArray c entries')[i]'(by
      rw [sentinelArray_length hc, lt_lineCount_iff hc]
      set pref := entries.takeWhile fun p ↦ decide (p.1 < k)
      set suff := entries.dropWhile fun p ↦ decide (p.1 < k)
      have hsplit : entries = pref ++ suff := (List.takeWhile_append_dropWhile).symm
      have her : entries' = pref ++ Cslib.SortedAssoc.erase k suff := by
        dsimp only [entries']
        conv_lhs => rw [hsplit]
        exact sortedAssoc_erase_append_prefix k pref suff (mem_takeWhile_lt_key k entries)
      rw [her, List.length_append]
      omega) =
    (sentinelArray c entries)[i]'(by
      rw [sentinelArray_length hc, lt_lineCount_iff hc]
      have hle : (entries.takeWhile fun p ↦ decide (p.1 < k)).length ≤ entries.length :=
        (List.takeWhile_prefix _).length_le
      omega) := by
  dsimp only
  set pref := entries.takeWhile fun p ↦ decide (p.1 < k)
  set suff := entries.dropWhile fun p ↦ decide (p.1 < k)
  have hsplit : entries = pref ++ suff := (List.takeWhile_append_dropWhile).symm
  have her :
      Cslib.SortedAssoc.erase k entries = pref ++ Cslib.SortedAssoc.erase k suff := by
    conv_lhs => rw [hsplit]
    exact sortedAssoc_erase_append_prefix k pref suff (mem_takeWhile_lt_key k entries)
  have hle : pref.length ≤ entries.length := (List.takeWhile_prefix _).length_le
  have hi_er : i < (sentinelArray c (Cslib.SortedAssoc.erase k entries)).length := by
    rw [sentinelArray_length hc, lt_lineCount_iff hc, her, List.length_append]
    omega
  have hi_orig : i < (sentinelArray c entries).length := by
    rw [sentinelArray_length hc, lt_lineCount_iff hc]
    omega
  rw [sentinelArray_getElem hc _ hi_er, sentinelArray_getElem hc _ hi_orig]
  congr 1
  have h1 :
      (Cslib.SortedAssoc.erase k entries)[i * c]'(by rw [her, List.length_append]; omega) =
        pref[i * c]'hi := by
    simp [her, List.getElem_append_left hi]
  have h2 : entries[i * c]'(by omega) = pref[i * c]'hi := by
    simp [hsplit, List.getElem_append_left hi]
  rw [h1, h2]

/-! ### Unconditional Non-Degenerate Multi-Level B+-Tree Witness -/

/-- Concrete height-2 persistent B+-tree of minimum degree `t = 8` with two multi-cache-line leaf
nodes (`8` KV pairs each, separated by key `90`, `16` total KV pairs). -/
@[expose] def sampleTwoLeafBPlusTree : Cslib.DataStructure.BPlusTree ℕ ℕ :=
  .node
    (.leaf [(10, 0), (20, 1), (30, 2), (40, 3), (50, 4), (60, 5), (70, 6), (80, 7)])
    [(90, .leaf [(90, 8), (100, 9), (110, 10), (120, 11), (130, 12), (140, 13), (150, 14),
      (160, 15)])]

/-- Post-crash state of `sampleTwoLeafBPlusTree` with wiped volatile Sentinel Arrays (`[]`). -/
@[expose] def sampleTwoLeafCrashed : SentinelBPlusTree ℕ ℕ :=
  .node
    (.leaf [(10, 0), (20, 1), (30, 2), (40, 3), (50, 4), (60, 5), (70, 6), (80, 7)] [])
    [(90, .leaf [(90, 8), (100, 9), (110, 10), (120, 11), (130, 12), (140, 13), (150, 14),
      (160, 15)] [])]

/-- Unconditional non-degenerate intended-domain witness: constructs a height-2 well-formed
`SentinelBPlusTree ℕ ℕ` (`t = 8`, `c = 4` KV pairs/cache line, `s = 8` sentinels/cache line) with
two 2-cache-line leaves, verifying well-formedness, sentinel consistency, end-to-end lookup,
2-miss leaf paging bound, exact crash recovery from wiped sentinels, insertion, deletion, and
zero-write value update. -/
theorem nonvacuity_sentinelBPlusTree :
    let st := SentinelBPlusTree.ofBPlusTree 4 sampleTwoLeafBPlusTree
    st.toBPlusTree.IsWF 8 ∧
      st.toBPlusTree.height = 2 ∧
      st.SentinelConsistent 4 ∧
      st.lookup 4 140 = some 13 ∧
      (st.leafSearchTrace 4 8 140).2.toFinset.card = 2 ∧
      SentinelBPlusTree.ofBPlusTree 4 sampleTwoLeafCrashed.toBPlusTree = st ∧
      (st.insert 4 8 145 999).lookup 4 145 = some 999 ∧
      (st.erase 4 8 140).lookup 4 140 = none ∧
      (st.updateValue 140 777).SentinelConsistent 4 := by
  dsimp only
  have hwf : sampleTwoLeafBPlusTree.IsWF 8 := by decide
  have hst_wf : (SentinelBPlusTree.ofBPlusTree 4 sampleTwoLeafBPlusTree).toBPlusTree.IsWF 8 := by
    rw [SentinelBPlusTree.toBPlusTree_ofBPlusTree]
    exact hwf
  have hcons := SentinelBPlusTree.ofBPlusTree_consistent 4 sampleTwoLeafBPlusTree
  have hheight :
      (SentinelBPlusTree.ofBPlusTree 4 sampleTwoLeafBPlusTree).toBPlusTree.height = 2 := by
    rw [SentinelBPlusTree.toBPlusTree_ofBPlusTree]
    decide
  have hlookup :
      (SentinelBPlusTree.ofBPlusTree 4 sampleTwoLeafBPlusTree).lookup 4 140 = some 13 := by
    rw [SentinelBPlusTree.lookup_eq_list_lookup (by omega) hst_wf hcons 140,
      SentinelBPlusTree.toBPlusTree_ofBPlusTree]
    decide
  have hmisses :
      let st := SentinelBPlusTree.ofBPlusTree 4 sampleTwoLeafBPlusTree
      (st.leafSearchTrace 4 8 140).2.toFinset.card = 2 := by
    dsimp only
    have htrace :
        (SentinelBPlusTree.ofBPlusTree 4 sampleTwoLeafBPlusTree).leafSearchTrace 4 8 140 =
          sentinelSearchWithTrace 4 8
            [(90, 8), (100, 9), (110, 10), (120, 11), (130, 12), (140, 13), (150, 14), (160, 15)]
            (sentinelArray 4
              [(90, 8), (100, 9), (110, 10), (120, 11), (130, 12), (140, 13), (150, 14), (160, 15)])
            140 := by
      simp only [sampleTwoLeafBPlusTree, SentinelBPlusTree.ofBPlusTree,
        SentinelBPlusTree.ofBPlusTreeRest, SentinelBPlusTree.leafSearchTrace_node_cons,
        SentinelBPlusTree.leafSearchTrace_node_nil, SentinelBPlusTree.leafSearchTrace_leaf]
      split_ifs with h90
      · rfl
      · omega
    rw [htrace]
    exact sentinelSearch_misses_eq_two_of_le_s (by omega) (by decide) (by decide) 140
  have hcrash :
      SentinelBPlusTree.ofBPlusTree 4 sampleTwoLeafCrashed.toBPlusTree =
        SentinelBPlusTree.ofBPlusTree 4 sampleTwoLeafBPlusTree :=
    SentinelBPlusTree.crash_recovery_exact hcons (by
      rw [SentinelBPlusTree.toBPlusTree_ofBPlusTree]
      rfl)
  refine ⟨hst_wf, hheight, hcons, hlookup, hmisses, hcrash, ?_, ?_, ?_⟩
  · exact SentinelBPlusTree.lookup_insert_self (by omega) hst_wf 145 999
  · exact SentinelBPlusTree.lookup_erase_self (by omega) hst_wf 140
  · exact SentinelBPlusTree.updateValue_consistent hcons 140 777

end Papers.arxiv_2106_00323
