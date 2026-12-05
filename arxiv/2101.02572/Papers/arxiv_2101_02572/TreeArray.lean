module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Levasseur, ""Pass the Buck" on a
   Rooted Tree", arXiv:2101.02572, https://arxiv.org/abs/2101.02572. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Parent-Array Representation and Direct Restoration Computation

Formalization of Section 4 of Kenneth Levasseur's *"Pass the Buck" on a Rooted Tree*
(`arXiv:2101.02572`): `1`-based parent arrays (`toParentMap`, `IsValidParentArray`, `arrayRoot`,
`arrayChildren`, `arrayIsLeaf`, `arrayDescendants`), BFS edge-list conversion
(`simpleGraphOfEdges`, `treeArrayOfEdges`, `treeArrayOfEdges_sound`), `OrderedTree (Fin n)`
conversion and bottom-up restoration (`toOrderedTree`, `treeRootRestDirect`, `treePeriodDirect`,
`treeRestorationDirect`, `directRestorationList`), and verified paper examples (`test1`, `test2`,
`completeBinaryTree3`).
-/

public section

namespace Papers.arxiv_2101_02572

/-! ### 1. Parent-Array Representation of Rooted Trees -/

/-- Convert a `1`-based parent array `T : Fin n → ℕ` with fallback root `r` to a parent map. -/
@[expose] def toParentMap {n : ℕ} (T : Fin n → ℕ) (r k : Fin n) : Fin n :=
  if h : 0 < T k ∧ T k ≤ n then ⟨T k - 1, by omega⟩ else r

/-- Definitional characterization of `toParentMap`. -/
theorem toParentMap_def {n : ℕ} (T : Fin n → ℕ) (r k : Fin n) :
    toParentMap T r k = if h : 0 < T k ∧ T k ≤ n then ⟨T k - 1, by omega⟩ else r := rfl

/-- At any entry with `T k = 0`, `toParentMap T r k` returns `r`. -/
theorem toParentMap_of_zero {n : ℕ} {T : Fin n → ℕ} {r k : Fin n} (hk : T k = 0) :
    toParentMap T r k = r :=
  (toParentMap_def T r k).trans (dite_eq_right fun _ ↦ absurd hk (by omega))

/-- At any entry with `0 < T k ≤ n`, `toParentMap T r k = ⟨T k - 1, _⟩`. -/
theorem toParentMap_of_pos_le {n : ℕ} {T : Fin n → ℕ} (r : Fin n) {k : Fin n}
    (hpos : 0 < T k) (hle : T k ≤ n) : toParentMap T r k = ⟨T k - 1, by omega⟩ :=
  (toParentMap_def T r k).trans (dite_eq_left ⟨hpos, hle⟩)

/-- If `T k = j.1 + 1`, then `toParentMap T r k = j`. -/
theorem toParentMap_eq_of_eq_succ {n : ℕ} {T : Fin n → ℕ} (r : Fin n) {k j : Fin n}
    (hk : T k = j.1 + 1) : toParentMap T r k = j := by
  rw [toParentMap_of_pos_le r (by omega) (by omega)]; ext; simp [hk]

/-- Validity predicate for a `1`-based parent array `T : Fin n → ℕ` rooted at `r : Fin n`. -/
def IsValidParentArray {n : ℕ} (T : Fin n → ℕ) (r : Fin n) : Prop :=
  T r = 0 ∧ (∀ k : Fin n, k ≠ r → 0 < T k ∧ T k ≤ n) ∧
    ∀ k : Fin n, ∃ m : ℕ, (toParentMap T r)^[m] k = r

/-- Definitional characterization of `IsValidParentArray`. -/
theorem isValidParentArray_def {n : ℕ} (T : Fin n → ℕ) (r : Fin n) :
    IsValidParentArray T r ↔ T r = 0 ∧ (∀ k : Fin n, k ≠ r → 0 < T k ∧ T k ≤ n) ∧
      ∀ k : Fin n, ∃ m : ℕ, (toParentMap T r)^[m] k = r := Iff.rfl

/-- Under `IsValidParentArray T r`, the root entry `T r` is `0`. -/
theorem IsValidParentArray.root_eq_zero {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) : T r = 0 := hT.1
/-- Under `IsValidParentArray T r`, every non-root `k ≠ r` satisfies `0 < T k ∧ T k ≤ n`. -/
theorem IsValidParentArray.pos_le_of_ne {n : ℕ} {T : Fin n → ℕ} {r k : Fin n}
    (hT : IsValidParentArray T r) (hk : k ≠ r) : 0 < T k ∧ T k ≤ n := hT.2.1 k hk
/-- Under `IsValidParentArray T r`, every vertex reaches `r` under `toParentMap T r`. -/
theorem IsValidParentArray.exists_iterate_eq_root {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k : Fin n) : ∃ m : ℕ, (toParentMap T r)^[m] k = r :=
  hT.2.2 k
/-- Under `IsValidParentArray T r`, `toParentMap T r` fixes `r`. -/
theorem IsValidParentArray.toParentMap_root {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) : toParentMap T r r = r := toParentMap_of_zero hT.root_eq_zero
/-- Under `IsValidParentArray T r`, `T k = 0` iff `k = r`. -/
theorem IsValidParentArray.eq_root_iff_zero {n : ℕ} {T : Fin n → ℕ} {r k : Fin n}
    (hT : IsValidParentArray T r) : T k = 0 ↔ k = r :=
  ⟨fun hk ↦ by_contra fun h ↦ by have := (hT.pos_le_of_ne h).1; omega, (· ▸ hT.root_eq_zero)⟩

/-- A valid parent array induces a tree via `SimpleGraph.graphOfParentMap`. -/
theorem IsValidParentArray.isTree_graphOfParentMap {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) : (SimpleGraph.graphOfParentMap (toParentMap T r)).IsTree :=
  SimpleGraph.isTree_graphOfParentMap hT.toParentMap_root hT.exists_iterate_eq_root

private noncomputable def parentDepth {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k : Fin n) : ℕ := by
  classical exact Nat.find (hT.exists_iterate_eq_root k)
private lemma parentDepth_root {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) : parentDepth hT r = 0 := by classical simp [parentDepth]
private lemma parentDepth_eq_zero_iff {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k : Fin n) : parentDepth hT k = 0 ↔ k = r := by
  classical exact ⟨(Nat.find_eq_zero _).mp, fun h ↦ h ▸ parentDepth_root hT⟩
private lemma iterate_parentDepth {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k : Fin n) : (toParentMap T r)^[parentDepth hT k] k = r := by
  classical exact Nat.find_spec (hT.exists_iterate_eq_root k)

private lemma parentDepth_succ {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) {k : Fin n} (hk : k ≠ r) :
    parentDepth hT (toParentMap T r k) + 1 = parentDepth hT k := by
  classical
  have hpos : 0 < parentDepth hT k :=
    Nat.pos_iff_ne_zero.mpr fun h0 ↦ hk ((parentDepth_eq_zero_iff hT k).mp h0)
  have hle : parentDepth hT (toParentMap T r k) ≤ parentDepth hT k - 1 := Nat.find_le <| by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    exact iterate_parentDepth hT k
  have hge : parentDepth hT k ≤ parentDepth hT (toParentMap T r k) + 1 := Nat.find_le <| by
    rw [Function.iterate_succ_apply]; exact iterate_parentDepth hT (toParentMap T r k)
  omega

private lemma parentDepth_lt {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k : Fin n) : parentDepth hT k < n := by
  classical
  have hinj : ∀ a b, a < b → b ≤ parentDepth hT k →
      (toParentMap T r)^[a] k ≠ (toParentMap T r)^[b] k := fun a b hab hb he ↦ by
    have hlt : parentDepth hT k - (b - a) < parentDepth hT k := by omega
    refine Nat.find_min (hT.exists_iterate_eq_root k) hlt ?_
    rw [show parentDepth hT k - (b - a) = (parentDepth hT k - b) + a by omega,
      Function.iterate_add_apply, he, ← Function.iterate_add_apply,
      show (parentDepth hT k - b) + b = parentDepth hT k by omega]
    exact iterate_parentDepth hT k
  have hnd : ((List.range (parentDepth hT k + 1)).map fun i ↦ (toParentMap T r)^[i] k).Nodup :=
    List.Nodup.map_on (fun i hi j hj heq ↦ by
      rw [List.mem_range] at hi hj; by_contra hne
      exact (Nat.lt_or_lt_of_ne hne).elim (fun h ↦ hinj i j h (by omega) heq)
        (fun h ↦ hinj j i h (by omega) heq.symm)) List.nodup_range
  have hlen := hnd.length_le_card; simp only [List.length_map, List.length_range,
    Fintype.card_fin] at hlen; omega

/-- Find the root of a `1`-based parent array `T` as the first index with entry `0`. -/
def arrayRoot {n : ℕ} (T : Fin n → ℕ) : Option (Fin n) :=
  (List.finRange n).find? fun k ↦ T k == 0
/-- Definitional characterization of `arrayRoot`. -/
theorem arrayRoot_def {n : ℕ} (T : Fin n → ℕ) :
    arrayRoot T = (List.finRange n).find? fun k ↦ T k == 0 := (rfl)

/-- On a valid parent array `T` with root `r`, `arrayRoot T = some r`. -/
theorem arrayRoot_eq_some {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) : arrayRoot T = some r := by
  rw [arrayRoot_def]; cases hfind : (List.finRange n).find? (fun k ↦ T k == 0) with
  | none =>
    have := List.find?_eq_none.mp hfind r (List.mem_finRange r); simp [hT.root_eq_zero] at this
  | some x =>
    have hx := List.find?_some hfind; simp only [beq_iff_eq] at hx
    exact congrArg some ((hT.eq_root_iff_zero).mp hx)

/-- List of children of `k` in a `1`-based parent array `T`. -/
@[expose] def arrayChildren {n : ℕ} (T : Fin n → ℕ) (k : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i ↦ T i == k.1 + 1
/-- Definitional characterization of `arrayChildren`. -/
theorem arrayChildren_def {n : ℕ} (T : Fin n → ℕ) (k : Fin n) :
    arrayChildren T k = (List.finRange n).filter fun i ↦ T i == k.1 + 1 := rfl
/-- Membership characterization for `arrayChildren`. -/
@[simp] theorem mem_arrayChildren_iff {n : ℕ} (T : Fin n → ℕ) (k i : Fin n) :
    i ∈ arrayChildren T k ↔ T i = k.1 + 1 := by simp [arrayChildren_def]
/-- The child list `arrayChildren T k` has no duplicate entries. -/
theorem nodup_arrayChildren {n : ℕ} (T : Fin n → ℕ) (k : Fin n) :
    (arrayChildren T k).Nodup := (List.nodup_finRange n).filter _

/-- On a valid parent array, `i ∈ arrayChildren T k ↔ i ≠ r ∧ toParentMap T r i = k`. -/
theorem mem_arrayChildren_iff_toParentMap {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k i : Fin n) :
    i ∈ arrayChildren T k ↔ i ≠ r ∧ toParentMap T r i = k := by
  rw [mem_arrayChildren_iff]
  refine ⟨fun hi ↦ ⟨fun h ↦ by subst h; have := hT.root_eq_zero; omega,
    toParentMap_eq_of_eq_succ r hi⟩, fun ⟨hne, hp⟩ ↦ ?_⟩
  obtain ⟨hpos, hle⟩ := hT.pos_le_of_ne hne
  have hval := congrArg Fin.val hp; rw [toParentMap_of_pos_le r hpos hle] at hval
  dsimp at hval; omega

private lemma child_parentDepth {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) {k c : Fin n} (hc : c ∈ arrayChildren T k) :
    parentDepth hT c = parentDepth hT k + 1 := by
  obtain ⟨hc_ne, hc_p⟩ := (mem_arrayChildren_iff_toParentMap hT k c).mp hc
  have := parentDepth_succ hT hc_ne; rw [hc_p] at this; omega

private lemma validParent_rec {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) {P : Fin n → Prop}
    (hstep : ∀ k, (∀ c ∈ arrayChildren T k, P c) → P k) (k : Fin n) : P k := by
  have haux : ∀ m (j : Fin n), n - 1 - parentDepth hT j = m → P j := fun m ↦ by
    induction m with
    | zero => intro j hj; have := parentDepth_lt hT j; exact hstep j fun c hc ↦
        absurd (parentDepth_lt hT c) (by have := child_parentDepth hT hc; omega)
    | succ m ih => intro j hj; exact hstep j fun c hc ↦
        have := child_parentDepth hT hc; have := parentDepth_lt hT c; ih c (by omega)
  exact haux (n - 1 - parentDepth hT k) k rfl

private lemma fuel_eq_of_step {β : Type*} {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (g : Fin n → List β → β) (F : ℕ → Fin n → β)
    (hF : ∀ f k, F (f + 1) k = g k ((arrayChildren T k).map (F f))) (k : Fin n) :
    ∀ f₁ f₂, n - parentDepth hT k ≤ f₁ → n - parentDepth hT k ≤ f₂ → F f₁ k = F f₂ k :=
  validParent_rec hT (P := fun k ↦ ∀ f₁ f₂,
      n - parentDepth hT k ≤ f₁ → n - parentDepth hT k ≤ f₂ → F f₁ k = F f₂ k)
    (fun j ih f₁ f₂ hf₁ hf₂ ↦ by
      have := parentDepth_lt hT j; cases f₁ with | zero => omega | succ f₁' =>
      cases f₂ with | zero => omega | succ f₂' =>
      rw [hF, hF]; congr 1; exact List.map_congr_left fun c hc ↦
        have := child_parentDepth hT hc; ih c hc f₁' f₂' (by omega) (by omega)) k

/-- Boolean leaf test for vertex `j` in a `1`-based parent array `T`. -/
def arrayIsLeaf {n : ℕ} (T : Fin n → ℕ) (j : Fin n) : Bool := (arrayChildren T j).isEmpty
/-- Definitional characterization of `arrayIsLeaf`. -/
theorem arrayIsLeaf_def {n : ℕ} (T : Fin n → ℕ) (j : Fin n) :
    arrayIsLeaf T j = (arrayChildren T j).isEmpty := (rfl)
/-- `arrayIsLeaf T j = true` iff `j` has no children. -/
@[simp] theorem arrayIsLeaf_eq_true_iff {n : ℕ} (T : Fin n → ℕ) (j : Fin n) :
    arrayIsLeaf T j = true ↔ arrayChildren T j = [] := by simp [arrayIsLeaf_def]
/-- `arrayIsLeaf T j = false` iff `arrayChildren T j` is nonempty. -/
theorem arrayIsLeaf_eq_false_iff {n : ℕ} (T : Fin n → ℕ) (j : Fin n) :
    arrayIsLeaf T j = false ↔ arrayChildren T j ≠ [] := by simp [arrayIsLeaf_def]

/-- Depth-bounded helper computing the descendants of `j` in `T`. -/
def arrayDescendantsFuel {n : ℕ} (fuel : ℕ) (T : Fin n → ℕ) (j : Fin n) : List (Fin n) :=
  match fuel with
  | 0 => []
  | f + 1 => let cs := arrayChildren T j; cs ++ cs.flatMap (arrayDescendantsFuel f T)

private lemma arrayDescendantsFuel_succ {n : ℕ} (fuel : ℕ) (T : Fin n → ℕ) (j : Fin n) :
    arrayDescendantsFuel (fuel + 1) T j =
      arrayChildren T j ++ ((arrayChildren T j).map (arrayDescendantsFuel fuel T)).flatten := by
  simp only [arrayDescendantsFuel, List.flatMap_def]

/-- List of proper descendants of `j` in a `1`-based parent array `T`. -/
def arrayDescendants {n : ℕ} (T : Fin n → ℕ) (j : Fin n) : List (Fin n) :=
  arrayDescendantsFuel n T j
/-- Definitional characterization of `arrayDescendants`. -/
theorem arrayDescendants_def {n : ℕ} (T : Fin n → ℕ) (j : Fin n) :
    arrayDescendants T j = arrayDescendantsFuel n T j := (rfl)

/-- At a leaf `j`, `arrayDescendants T j = []`. -/
theorem arrayDescendants_of_isLeaf {n : ℕ} {T : Fin n → ℕ} {j : Fin n}
    (hleaf : arrayIsLeaf T j = true) : arrayDescendants T j = [] := by
  have hrew : arrayDescendants T j = arrayDescendantsFuel ((n - 1) + 1) T j :=
    congrArg (fun f ↦ arrayDescendantsFuel f T j) (Nat.sub_add_cancel j.pos).symm
  rw [hrew, arrayDescendantsFuel_succ, (arrayIsLeaf_eq_true_iff T j).mp hleaf]; rfl

/-- On a valid parent array, `arrayDescendants` satisfies the paper's recursive expansion. -/
theorem arrayDescendants_eq {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (j : Fin n) :
    arrayDescendants T j =
      arrayChildren T j ++ (arrayChildren T j).flatMap (arrayDescendants T) := by
  have hrew : arrayDescendants T j = arrayDescendantsFuel ((n - 1) + 1) T j :=
    congrArg (fun f ↦ arrayDescendantsFuel f T j) (Nat.sub_add_cancel j.pos).symm
  rw [hrew, arrayDescendantsFuel_succ, List.flatMap_def]; congr 2
  refine List.map_congr_left fun c hc ↦ ?_
  have := child_parentDepth hT hc; have := parentDepth_lt hT c; rw [arrayDescendants_def]
  exact fuel_eq_of_step hT (fun k xs ↦ arrayChildren T k ++ xs.flatten)
    (fun f k ↦ arrayDescendantsFuel f T k) (fun f k ↦ arrayDescendantsFuel_succ f T k)
    c (n - 1) n (by omega) (by omega)

/-! ### 2. Undirected Edge Lists and BFS Tree-Array Conversion -/

/-- Boolean adjacency predicate on `Fin n` induced by a `1`-based undirected edge list. -/
@[expose] def undirectedAdjOfList (n : ℕ) (edges : List (ℕ × ℕ)) (u v : Fin n) : Bool :=
  (u.1 + 1, v.1 + 1) ∈ edges || (v.1 + 1, u.1 + 1) ∈ edges
/-- Definitional characterization of `undirectedAdjOfList`. -/
theorem undirectedAdjOfList_def (n : ℕ) (edges : List (ℕ × ℕ)) (u v : Fin n) :
    undirectedAdjOfList n edges u v =
      ((u.1 + 1, v.1 + 1) ∈ edges || (v.1 + 1, u.1 + 1) ∈ edges) := rfl
/-- `undirectedAdjOfList` is symmetric in `u` and `v`. -/
theorem undirectedAdjOfList_symm (n : ℕ) (edges : List (ℕ × ℕ)) (u v : Fin n) :
    undirectedAdjOfList n edges u v = undirectedAdjOfList n edges v u := by
  simp only [undirectedAdjOfList_def, Bool.or_comm]

/-- `SimpleGraph (Fin n)` induced by a `1`-based undirected edge list `edges`. -/
def simpleGraphOfEdges (n : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ undirectedAdjOfList n edges u v = true
  symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦
    ⟨hne.symm, (undirectedAdjOfList_symm n edges _ _).symm.trans hadj⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
/-- Adjacency characterization for `simpleGraphOfEdges`. -/
@[simp] theorem simpleGraphOfEdges_adj (n : ℕ) (edges : List (ℕ × ℕ)) (u v : Fin n) :
    (simpleGraphOfEdges n edges).Adj u v ↔ u ≠ v ∧ undirectedAdjOfList n edges u v = true :=
  Iff.rfl
/-- Decidable adjacency instance for `simpleGraphOfEdges`. -/
instance instDecidableRelSimpleGraphOfEdgesAdj (n : ℕ) (edges : List (ℕ × ℕ)) :
    DecidableRel (simpleGraphOfEdges n edges).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ undirectedAdjOfList n edges u v = true))

/-- Single-round edge scan for breadth-first traversal on `0..n-1`. -/
@[expose] def bfsScanEdges (n d : ℕ) (frontier : List ℕ) :
    List ℕ → List ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → List ℕ × List ℕ × List (ℕ × ℕ × ℕ)
  | nq, vis, acc, [] => (nq, vis, acc)
  | nq, vis, acc, (a, b) :: rest =>
    if 0 < a && a ≤ n && 0 < b && b ≤ n then
      let u := a - 1; let v := b - 1
      if frontier.elem u && !(vis.elem v) then
        bfsScanEdges n d frontier (v :: nq) (v :: vis) ((v, a, d) :: acc) rest
      else if frontier.elem v && !(vis.elem u) then
        bfsScanEdges n d frontier (u :: nq) (u :: vis) ((u, b, d) :: acc) rest
      else bfsScanEdges n d frontier nq vis acc rest
    else bfsScanEdges n d frontier nq vis acc rest

/-- Breadth-first traversal on `0..n-1` producing `(vIdx, parent1Idx, depth)` records. -/
@[expose] def bfsLoopNat (n : ℕ) (edges : List (ℕ × ℕ)) :
    ℕ → ℕ → List ℕ → List ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | 0, _, _, _, acc => acc
  | fuel + 1, d, frontier, vis, acc => if frontier.isEmpty then acc else
      let (nq', vis', acc') := bfsScanEdges n d frontier [] vis acc edges
      bfsLoopNat n edges fuel (d + 1) nq' vis' acc'

/-- Soundness validation of a candidate `(parents, depths)` pair against `edges` and root `r`. -/
@[expose] def isValidTreeArrayForEdges (n : ℕ) (edges : List (ℕ × ℕ)) (r : Fin n)
    (parents depths : List ℕ) : Bool :=
  let T : Fin n → ℕ := fun k ↦ parents.getD k.1 0
  let D : Fin n → ℕ := fun k ↦ depths.getD k.1 0
  (T r == 0) && (D r == 0) &&
  (List.finRange n).all (fun k ↦ k == r || (0 < T k && T k ≤ n &&
    D k == D (toParentMap T r k) + 1 && undirectedAdjOfList n edges k (toParentMap T r k))) &&
  edges.all fun e ↦ if h1 : 0 < e.1 ∧ e.1 ≤ n then if h2 : 0 < e.2 ∧ e.2 ≤ n then
    let u : Fin n := ⟨e.1 - 1, by omega⟩; let v : Fin n := ⟨e.2 - 1, by omega⟩
    u != v && (T u == v.1 + 1 || T v == u.1 + 1) else false else false

/-- Convert undirected `edges` on `1..n` with root `root` into a `1`-based parent array via
BFS, returning `none` unless `root ∈ 1..n`, `edges.length + 1 = n`, and `edges` is a tree. -/
@[expose] def treeArrayOfEdges (n : ℕ) (edges : List (ℕ × ℕ)) (root : ℕ) :
    Option (Fin n → ℕ) :=
  if hroot : 0 < root ∧ root ≤ n then if edges.length + 1 == n then
    let r : Fin n := ⟨root - 1, by omega⟩
    let acc := bfsLoopNat n edges n 1 [r.1] [r.1] [(r.1, 0, 0)]
    let f (g : ℕ × ℕ → ℕ) := (List.range n).map fun i ↦ (acc.lookup i).elim 0 g
    let parents := f Prod.fst
    if isValidTreeArrayForEdges n edges r parents (f Prod.snd) then
      some (fun k ↦ parents.getD k.1 0) else none
  else none else none

/-- Any successful call `treeArrayOfEdges n edges root = some T` implies `0 < root ≤ n`. -/
theorem treeArrayOfEdges_bounds {n : ℕ} {edges : List (ℕ × ℕ)} {root : ℕ} {T : Fin n → ℕ}
    (h : treeArrayOfEdges n edges root = some T) : 0 < root ∧ root ≤ n := by
  rw [treeArrayOfEdges] at h; split_ifs at h with hroot; exact hroot
/-- If `treeArrayOfEdges n edges root = some T`, then `edges.length + 1 = n`. -/
theorem treeArrayOfEdges_edges_length {n : ℕ} {edges : List (ℕ × ℕ)} {root : ℕ} {T : Fin n → ℕ}
    (h : treeArrayOfEdges n edges root = some T) : edges.length + 1 = n := by
  rw [treeArrayOfEdges] at h; split_ifs at h with hroot hlen; exact beq_iff_eq.mp hlen

private lemma reach_root_of_depth_step {n : ℕ} {T : Fin n → ℕ} {r : Fin n} (D : Fin n → ℕ)
    (hDr : D r = 0) (hstep : ∀ k : Fin n, k ≠ r → D k = D (toParentMap T r k) + 1) :
    ∀ (d : ℕ) (k : Fin n), D k = d → ∃ m : ℕ, (toParentMap T r)^[m] k = r := fun d ↦ by
  induction d with
  | zero => intro k hk; exact ⟨0, by_contra fun hkr ↦ by have := hstep k hkr; omega⟩
  | succ d ih =>
    intro k hk; have hkr : k ≠ r := by rintro rfl; omega
    have := hstep k hkr; obtain ⟨m, hm⟩ := ih (toParentMap T r k) (by omega)
    exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩

/-- Soundness of `treeArrayOfEdges`: `some T` gives a valid parent array and spanning tree. -/
theorem treeArrayOfEdges_sound {n : ℕ} {edges : List (ℕ × ℕ)} {root : ℕ} {T : Fin n → ℕ}
    (h : treeArrayOfEdges n edges root = some T) :
    let hr := treeArrayOfEdges_bounds h
    let r : Fin n := ⟨root - 1, by omega⟩
    IsValidParentArray T r ∧
      SimpleGraph.graphOfParentMap (toParentMap T r) = simpleGraphOfEdges n edges ∧
      (simpleGraphOfEdges n edges).IsTree := by
  intro hr r; rw [treeArrayOfEdges] at h; split_ifs at h with hlen
  dsimp only at h; split_ifs at h with hvalid
  let acc := bfsLoopNat n edges n 1 [r.1] [r.1] [(r.1, 0, 0)]
  let f (g : ℕ × ℕ → ℕ) := (List.range n).map fun i ↦ (acc.lookup i).elim 0 g
  let T₀ : Fin n → ℕ := fun k ↦ (f Prod.fst).getD k.1 0
  let D₀ : Fin n → ℕ := fun k ↦ (f Prod.snd).getD k.1 0
  rw [← Option.some.inj h]
  simp only [isValidTreeArrayForEdges, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨⟨hr0, hDr0⟩, hk_all⟩, hadj_edges⟩
  have hk_ne : ∀ k, k ≠ r → (0 < T₀ k ∧ T₀ k ≤ n) ∧ D₀ k = D₀ (toParentMap T₀ r k) + 1 ∧
      undirectedAdjOfList n edges k (toParentMap T₀ r k) = true := fun k hk ↦
    (hk_all k).elim (fun h ↦ absurd h hk) fun h ↦ ⟨h.1.1, h.1.2, h.2⟩
  have hT : IsValidParentArray T₀ r := ⟨hr0, fun k hk ↦ (hk_ne k hk).1,
    fun k ↦ reach_root_of_depth_step D₀ hDr0 (fun u hu ↦ (hk_ne u hu).2.1) (D₀ k) k rfl⟩
  have hgraph : SimpleGraph.graphOfParentMap (toParentMap T₀ r) = simpleGraphOfEdges n edges := by
    ext u v; rw [SimpleGraph.graphOfParentMap_adj, simpleGraphOfEdges_adj]
    refine and_congr_right fun huv ↦ ⟨?_, ?_⟩
    · rintro (hu | hv)
      · exact hu ▸
          (hk_ne u fun h ↦ huv (by subst h; rw [hT.toParentMap_root] at hu; exact hu)).2.2
      · exact hv ▸ (undirectedAdjOfList_symm n edges _ _).trans
          (hk_ne v fun h ↦ huv (by subst h; rw [hT.toParentMap_root] at hv; exact hv.symm)).2.2
    · intro hadj
      have hpair : ∀ {x y : Fin n}, (x.1 + 1, y.1 + 1) ∈ edges →
          toParentMap T₀ r x = y ∨ toParentMap T₀ r y = x := fun {x y} hmem ↦ by
        have he := hadj_edges (x.1 + 1, y.1 + 1) hmem
        simp only [x.isLt, y.isLt, Nat.zero_lt_succ, Nat.succ_le_of_lt, and_self, dite_true,
          bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he
        exact he.2.elim (fun htx ↦ Or.inl (toParentMap_eq_of_eq_succ r htx))
          (fun hty ↦ Or.inr (toParentMap_eq_of_eq_succ r hty))
      rw [undirectedAdjOfList_def, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hadj
      exact hadj.elim hpair fun hmem ↦ (hpair hmem).symm
  exact ⟨hT, hgraph, hgraph ▸ hT.isTree_graphOfParentMap⟩

/-! ### 3. Conversion to `OrderedTree (Fin n)` and Direct Restoration -/

/-- Depth-bounded conversion of a `1`-based parent array `T` to `OrderedTree (Fin n)` at `k`. -/
@[expose] def toOrderedTreeFuel {n : ℕ} (fuel : ℕ) (T : Fin n → ℕ) (k : Fin n) :
    OrderedTree (Fin n) :=
  match fuel with
  | 0 => .node k []
  | f + 1 => .node k ((arrayChildren T k).map (toOrderedTreeFuel f T))

/-- Convert a `1`-based parent array `T : Fin n → ℕ` into an `OrderedTree (Fin n)` at `r`. -/
@[expose] def toOrderedTree {n : ℕ} (T : Fin n → ℕ) (r : Fin n) : OrderedTree (Fin n) :=
  toOrderedTreeFuel n T r
/-- Definitional characterization of `toOrderedTree`. -/
theorem toOrderedTree_def {n : ℕ} (T : Fin n → ℕ) (r : Fin n) :
    toOrderedTree T r = toOrderedTreeFuel n T r := rfl
/-- At fuel `0`, `toOrderedTreeFuel 0 T k` is the leaf `.node k []`. -/
@[simp] theorem toOrderedTreeFuel_zero {n : ℕ} (T : Fin n → ℕ) (k : Fin n) :
    toOrderedTreeFuel 0 T k = .node k [] := rfl
/-- At successor fuel, `toOrderedTreeFuel (fuel + 1) T k` expands `arrayChildren T k`. -/
theorem toOrderedTreeFuel_succ {n : ℕ} (fuel : ℕ) (T : Fin n → ℕ) (k : Fin n) :
    toOrderedTreeFuel (fuel + 1) T k =
      .node k ((arrayChildren T k).map (toOrderedTreeFuel fuel T)) := rfl
/-- The root label of `toOrderedTreeFuel fuel T k` is `k`. -/
@[simp] theorem toOrderedTreeFuel_label {n : ℕ} (fuel : ℕ) (T : Fin n → ℕ) (k : Fin n) :
    (toOrderedTreeFuel fuel T k).label = k := by cases fuel <;> rfl
/-- The root label of `toOrderedTree T k` is `k`. -/
@[simp] theorem toOrderedTree_label {n : ℕ} (T : Fin n → ℕ) (k : Fin n) :
    (toOrderedTree T k).label = k := toOrderedTreeFuel_label n T k

/-- Unfolding identity for `toOrderedTree` at any `k : Fin n` under `IsValidParentArray`. -/
theorem toOrderedTree_eq {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k : Fin n) :
    toOrderedTree T k = .node k ((arrayChildren T k).map (toOrderedTree T)) := by
  have hrew : toOrderedTree T k = toOrderedTreeFuel ((n - 1) + 1) T k :=
    congrArg (fun f ↦ toOrderedTreeFuel f T k) (Nat.sub_add_cancel k.pos).symm
  rw [hrew, toOrderedTreeFuel_succ]; congr 1; refine List.map_congr_left fun c hc ↦ ?_
  have := child_parentDepth hT hc; have := parentDepth_lt hT c; rw [toOrderedTree_def]
  exact fuel_eq_of_step hT OrderedTree.node (fun f k ↦ toOrderedTreeFuel f T k)
    (fun _ _ ↦ rfl) c (n - 1) n (by omega) (by omega)

private lemma mem_preOrderLabels_toOrderedTree_fwd {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k : Fin n) :
    ∀ x ∈ (toOrderedTree T k).preOrderLabels, parentDepth hT k ≤ parentDepth hT x ∧
      (toParentMap T r)^[parentDepth hT x - parentDepth hT k] x = k := by
  refine validParent_rec hT (P := fun k ↦ ∀ x ∈ (toOrderedTree T k).preOrderLabels,
      parentDepth hT k ≤ parentDepth hT x ∧
        (toParentMap T r)^[parentDepth hT x - parentDepth hT k] x = k) (fun j ih x hx ↦ ?_) k
  rw [toOrderedTree_eq hT j, OrderedTree.mem_preOrderLabels_node_iff] at hx
  rcases hx with rfl | ⟨t, ht, hxt⟩
  · exact ⟨le_rfl, by simp⟩
  · rw [List.mem_map] at ht; obtain ⟨c, hc, rfl⟩ := ht
    have := child_parentDepth hT hc; obtain ⟨_, hit⟩ := ih c hc x hxt
    refine ⟨by omega, ?_⟩
    rw [show parentDepth hT x - parentDepth hT j =
      (parentDepth hT x - parentDepth hT c) + 1 by omega, Function.iterate_succ_apply', hit,
      ((mem_arrayChildren_iff_toParentMap hT j c).mp hc).2]

private lemma mem_preOrderLabels_toOrderedTree_bwd {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) : ∀ (m : ℕ) (k x : Fin n), parentDepth hT k ≤ parentDepth hT x →
      parentDepth hT x - parentDepth hT k = m → (toParentMap T r)^[m] x = k →
      x ∈ (toOrderedTree T k).preOrderLabels := fun m ↦ by
  have hdepth_iter : ∀ (t : ℕ) (y : Fin n), t ≤ parentDepth hT y →
      parentDepth hT ((toParentMap T r)^[t] y) = parentDepth hT y - t := fun t ↦ by
    induction t with
    | zero => intro y _; simp
    | succ t iht =>
      intro y hty
      have := parentDepth_succ hT fun (hr : y = r) ↦ by rw [hr, parentDepth_root] at hty; omega
      rw [Function.iterate_succ_apply, iht (toParentMap T r y) (by omega)]; omega
  induction m with
  | zero =>
    intro k x _ _ hit; rw [Function.iterate_zero_apply] at hit; subst hit
    simpa only [toOrderedTree_label] using
      OrderedTree.label_mem_preOrderLabels (toOrderedTree T x)
  | succ m ih =>
    intro k x hle hm hit; set c := (toParentMap T r)^[m] x
    have hpc : toParentMap T r c = k := by rwa [Function.iterate_succ_apply'] at hit
    have hdc : parentDepth hT c = parentDepth hT k + 1 := by
      rw [hdepth_iter m x (by omega)]; omega
    have hc_ne : c ≠ r := fun hr ↦ by rw [hr, parentDepth_root] at hdc; omega
    rw [toOrderedTree_eq hT k, OrderedTree.mem_preOrderLabels_node_iff]
    exact Or.inr ⟨toOrderedTree T c, List.mem_map.mpr
      ⟨c, (mem_arrayChildren_iff_toParentMap hT k c).mpr ⟨hc_ne, hpc⟩, rfl⟩,
      ih c x (by omega) (by omega) rfl⟩

/-- On a valid parent array `T`, `(toOrderedTree T k).preOrderLabels` has no duplicates. -/
theorem preOrderLabels_toOrderedTree_nodup {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k : Fin n) : (toOrderedTree T k).preOrderLabels.Nodup := by
  refine validParent_rec hT (P := fun k ↦ (toOrderedTree T k).preOrderLabels.Nodup)
    (fun j ih ↦ ?_) k
  rw [toOrderedTree_eq hT j, OrderedTree.preOrderLabels_node, List.nodup_cons]
  refine ⟨fun hmem ↦ ?_, List.nodup_flatten.mpr ⟨fun xs hxs ↦ ?_, ?_⟩⟩
  · simp only [List.mem_flatten, List.mem_map] at hmem
    rcases hmem with ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, hjx⟩
    have := child_parentDepth hT hc; have := (mem_preOrderLabels_toOrderedTree_fwd hT c j hjx).1
    omega
  · rcases List.mem_map.mp hxs with ⟨_, ht, rfl⟩
    rcases List.mem_map.mp ht with ⟨c, hc, rfl⟩; exact ih c hc
  · rw [List.pairwise_map, List.pairwise_map]
    refine (nodup_arrayChildren T j).imp_of_mem fun {c₁ c₂} hc₁ hc₂ hcne x hx₁ hx₂ ↦ ?_
    have := child_parentDepth hT hc₁; have := child_parentDepth hT hc₂
    obtain ⟨_, hit₁⟩ := mem_preOrderLabels_toOrderedTree_fwd hT c₁ x hx₁
    obtain ⟨_, hit₂⟩ := mem_preOrderLabels_toOrderedTree_fwd hT c₂ x hx₂
    rw [show parentDepth hT x - parentDepth hT c₁ = parentDepth hT x - parentDepth hT c₂ by
      omega, hit₂] at hit₁; exact hcne hit₁.symm

/-- Every `k : Fin n` lies in `(toOrderedTree T r).preOrderLabels` for valid `T`. -/
theorem mem_preOrderLabels_toOrderedTree {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k : Fin n) : k ∈ (toOrderedTree T r).preOrderLabels :=
  mem_preOrderLabels_toOrderedTree_bwd hT (parentDepth hT k) r k
    (by rw [parentDepth_root hT]; exact Nat.zero_le _)
    (by rw [parentDepth_root hT]; exact Nat.sub_zero _) (iterate_parentDepth hT k)

/-- Membership in `(toOrderedTree T k).preOrderLabels` equals `x = k` or descendant in `T`. -/
theorem mem_preOrderLabels_toOrderedTree_iff_descendant {n : ℕ} {T : Fin n → ℕ} {r : Fin n}
    (hT : IsValidParentArray T r) (k x : Fin n) :
    x ∈ (toOrderedTree T k).preOrderLabels ↔ x = k ∨ x ∈ arrayDescendants T k := by
  refine validParent_rec hT
    (P := fun k ↦ x ∈ (toOrderedTree T k).preOrderLabels ↔ x = k ∨ x ∈ arrayDescendants T k)
    (fun j ih ↦ ?_) k
  rw [toOrderedTree_eq hT j, arrayDescendants_eq hT j,
    OrderedTree.mem_preOrderLabels_node_iff, List.mem_append, List.mem_flatMap]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨t, ht, hxt⟩)
    · exact Or.inl rfl
    · right; rw [List.mem_map] at ht; obtain ⟨c, hc, rfl⟩ := ht
      exact (ih c hc).mp hxt |>.elim (fun h ↦ h ▸ Or.inl hc) (fun h ↦ Or.inr ⟨c, hc, h⟩)
  · rintro (rfl | (hxc | ⟨c, hc, hxd⟩))
    · exact Or.inl rfl
    · exact Or.inr ⟨toOrderedTree T x, List.mem_map.mpr ⟨x, hxc, rfl⟩, by
        simpa only [toOrderedTree_label] using
          OrderedTree.label_mem_preOrderLabels (toOrderedTree T x)⟩
    · exact Or.inr ⟨toOrderedTree T c, List.mem_map.mpr ⟨c, hc, rfl⟩, (ih c hc).mpr (Or.inr hxd)⟩

mutual
  /-- Single-pass structural computation of `(R_root, P)` for an `OrderedTree α`. -/
  @[expose] def treeDirectPair {α : Type*} : OrderedTree α → ℕ × ℕ
    | .node _ cs =>
      let pairs := treeDirectPairList cs
      let rootVal := pairs.foldr (fun p acc ↦ Nat.lcm p.2 acc) 1
      (rootVal, (cs.length + 2) * rootVal - (pairs.map fun p ↦ (rootVal / p.2) * p.1).sum)

  /-- Structural helper mapping `treeDirectPair` over a list of child subtrees. -/
  @[expose] def treeDirectPairList {α : Type*} : List (OrderedTree α) → List (ℕ × ℕ)
    | [] => []
    | c :: cs => treeDirectPair c :: treeDirectPairList cs
end
private lemma treeDirectPairList_eq_map {α : Type*} (cs : List (OrderedTree α)) :
    treeDirectPairList cs = cs.map treeDirectPair := by
  induction cs with | nil => rfl | cons _ _ ih => simp [treeDirectPairList, ih]

/-- Direct bottom-up restoration number `R(t)` of an ordered tree `t`. -/
@[expose] def treeRootRestDirect {α : Type*} (t : OrderedTree α) : ℕ := (treeDirectPair t).1
/-- Direct bottom-up period `P(t)` of an ordered tree `t`. -/
@[expose] def treePeriodDirect {α : Type*} (t : OrderedTree α) : ℕ := (treeDirectPair t).2
private lemma foldr_map_lcm {β : Type*} (f : β → ℕ × ℕ) (xs : List β) :
    (xs.map f).foldr (fun p acc ↦ Nat.lcm p.2 acc) 1 =
      xs.foldr (fun x acc ↦ Nat.lcm (f x).2 acc) 1 := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]

/-- Recursive formula for `treeRootRestDirect` as the LCM of child periods. -/
theorem treeRootRestDirect_node {α : Type*} (l : α) (cs : List (OrderedTree α)) :
    treeRootRestDirect (.node l cs) =
      cs.foldr (fun c acc ↦ Nat.lcm (treePeriodDirect c) acc) 1 := by
  simp only [treeRootRestDirect, treeDirectPair, treeDirectPairList_eq_map, treePeriodDirect]
  exact foldr_map_lcm treeDirectPair cs
/-- On a leaf `.node l []`, `treeRootRestDirect (.node l []) = 1`. -/
@[simp] theorem treeRootRestDirect_leaf {α : Type*} (l : α) :
    treeRootRestDirect (.node l []) = 1 := rfl
/-- Recursive formula for `treePeriodDirect` in terms of `treeRootRestDirect`. -/
theorem treePeriodDirect_node {α : Type*} (l : α) (cs : List (OrderedTree α)) :
    treePeriodDirect (.node l cs) =
      (cs.length + 2) * treeRootRestDirect (.node l cs) -
        (cs.map fun c ↦
          (treeRootRestDirect (.node l cs) / treePeriodDirect c) * treeRootRestDirect c).sum := by
  simp only [treePeriodDirect, treeRootRestDirect, treeDirectPair, treeDirectPairList_eq_map,
    List.map_map]; rw [foldr_map_lcm]; rfl
/-- On a leaf `.node l []`, `treePeriodDirect (.node l []) = 2`. -/
@[simp] theorem treePeriodDirect_leaf {α : Type*} (l : α) :
    treePeriodDirect (.node l []) = 2 := rfl

/-- Every child's period divides the root restoration number of the parent node. -/
theorem treePeriodDirect_dvd_treeRootRestDirect {α : Type*} {l : α}
    {cs : List (OrderedTree α)} {c : OrderedTree α} (hc : c ∈ cs) :
    treePeriodDirect c ∣ treeRootRestDirect (.node l cs) := by
  rw [treeRootRestDirect_node]
  induction cs with
  | nil => nomatch hc
  | cons y ys ih =>
    exact (List.mem_cons.mp hc).elim (fun h ↦ h ▸ Nat.dvd_lcm_left _ _)
      fun h ↦ dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

/-- Every ordered tree `t` satisfies `0 < treeRootRestDirect t` and `2 * R(t) ≤ P(t)`. -/
theorem treeRootRestDirect_pos_and_two_mul_le {α : Type*} (t : OrderedTree α) :
    0 < treeRootRestDirect t ∧ 2 * treeRootRestDirect t ≤ treePeriodDirect t := by
  have hlcm : ∀ xs : List (OrderedTree α), (∀ x ∈ xs, 0 < treePeriodDirect x) →
      0 < xs.foldr (fun x acc ↦ Nat.lcm (treePeriodDirect x) acc) 1 := fun xs hf ↦ by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hf x List.mem_cons_self).ne'
        (ih fun y hy ↦ hf y (List.mem_cons_of_mem x hy)).ne')
  have hsum : ∀ (f : OrderedTree α → ℕ) (L : ℕ) (xs : List (OrderedTree α)),
      (∀ x ∈ xs, f x ≤ L) → (xs.map f).sum ≤ xs.length * L := fun f L xs hf ↦ by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := hf x List.mem_cons_self; have := ih fun y hy ↦ hf y (List.mem_cons_of_mem x hy)
      simp [List.length_cons, Nat.add_one_mul]; omega
  induction t with
  | node l cs ih =>
    refine ⟨?_, ?_⟩
    · rw [treeRootRestDirect_node]; exact hlcm cs fun c hc ↦ by have ⟨_, _⟩ := ih c hc; omega
    · rw [treePeriodDirect_node]; set L := treeRootRestDirect (.node l cs)
      have hle : (cs.map fun c ↦ (L / treePeriodDirect c) * treeRootRestDirect c).sum ≤
          cs.length * L := hsum _ L cs fun c hc ↦ by
        have ⟨_, _⟩ := ih c hc
        exact (Nat.mul_le_mul_left _ (by omega)).trans_eq
          (Nat.div_mul_cancel (treePeriodDirect_dvd_treeRootRestDirect hc))
      rw [Nat.add_mul] at *; omega

/-- The root restoration number `treeRootRestDirect t` is strictly positive. -/
theorem treeRootRestDirect_pos {α : Type*} (t : OrderedTree α) : 0 < treeRootRestDirect t :=
  (treeRootRestDirect_pos_and_two_mul_le t).1
/-- The root restoration number is strictly smaller than the period. -/
theorem treeRootRestDirect_lt_treePeriodDirect {α : Type*} (t : OrderedTree α) :
    treeRootRestDirect t < treePeriodDirect t := by
  have ⟨_, _⟩ := treeRootRestDirect_pos_and_two_mul_le t; omega
/-- Every ordered tree has period at least `2`. -/
theorem two_le_treePeriodDirect {α : Type*} (t : OrderedTree α) : 2 ≤ treePeriodDirect t := by
  have ⟨_, _⟩ := treeRootRestDirect_pos_and_two_mul_le t; omega
/-- Every ordered tree has strictly positive period `treePeriodDirect t`. -/
theorem treePeriodDirect_pos {α : Type*} (t : OrderedTree α) : 0 < treePeriodDirect t := by
  have := two_le_treePeriodDirect t; omega

mutual
  /-- Direct bottom-up restoration function `r[t, root, w]` evaluated at vertex label `w`. -/
  @[expose] def treeRestorationDirect {α : Type*} [DecidableEq α] : OrderedTree α → α → ℕ
    | .node l cs, w =>
      if w = l then treeRootRestDirect (.node l cs)
      else treeRestorationDirectSum (treeRootRestDirect (.node l cs)) cs w

  /-- Structural helper summing scaled child contributions for `treeRestorationDirect`. -/
  @[expose] def treeRestorationDirectSum {α : Type*} [DecidableEq α]
      (L : ℕ) : List (OrderedTree α) → α → ℕ
    | [], _ => 0
    | c :: cs, w =>
      (L / treePeriodDirect c) * treeRestorationDirect c w + treeRestorationDirectSum L cs w
end
private lemma treeRestorationDirectSum_eq_sum {α : Type*} [DecidableEq α]
    (L : ℕ) (cs : List (OrderedTree α)) (w : α) :
    treeRestorationDirectSum L cs w =
      (cs.map fun c ↦ (L / treePeriodDirect c) * treeRestorationDirect c w).sum := by
  induction cs with | nil => rfl | cons _ _ ih => simp [treeRestorationDirectSum, ih]

/-- Recursive expansion of `treeRestorationDirect` at a node `.node l cs`. -/
theorem treeRestorationDirect_node {α : Type*} [DecidableEq α]
    (l : α) (cs : List (OrderedTree α)) (w : α) :
    treeRestorationDirect (.node l cs) w = if w = l then treeRootRestDirect (.node l cs) else
      let L := treeRootRestDirect (.node l cs)
      (cs.map fun c ↦ (L / treePeriodDirect c) * treeRestorationDirect c w).sum := by
  simp only [treeRestorationDirect, treeRestorationDirectSum_eq_sum]
/-- At the root label `t.label`, `treeRestorationDirect t t.label = treeRootRestDirect t`. -/
@[simp] theorem treeRestorationDirect_self {α : Type*} [DecidableEq α] (t : OrderedTree α) :
    treeRestorationDirect t t.label = treeRootRestDirect t := by
  cases t; simp [treeRestorationDirect_node]
/-- If `w` does not appear in `t.preOrderLabels`, then `treeRestorationDirect t w = 0`. -/
theorem treeRestorationDirect_eq_zero_of_notMem {α : Type*} [DecidableEq α]
    {t : OrderedTree α} {w : α} (hw : w ∉ t.preOrderLabels) :
    treeRestorationDirect t w = 0 := by
  induction t with
  | node l cs ih =>
    rw [OrderedTree.mem_preOrderLabels_node_iff] at hw
    rw [treeRestorationDirect_node, ite_eq_right (fun h ↦ hw (Or.inl h))]
    refine List.sum_eq_zero_iff.mpr fun y hy ↦ ?_
    rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
    simp [ih c hc fun hmem ↦ hw (Or.inr ⟨c, hc, hmem⟩)]

/-- On a no-dup tree, `treeRestorationDirect (.node l cs) w` scales the matching child. -/
theorem treeRestorationDirect_child_of_nodup {α : Type*} [DecidableEq α]
    {l : α} {cs : List (OrderedTree α)} {c : OrderedTree α} {w : α}
    (hnd : (OrderedTree.node l cs).preOrderLabels.Nodup)
    (hc : c ∈ cs) (hw : w ∈ c.preOrderLabels) :
    treeRestorationDirect (.node l cs) w =
      (treeRootRestDirect (.node l cs) / treePeriodDirect c) * treeRestorationDirect c w := by
  rw [OrderedTree.preOrderLabels_node, List.nodup_cons, List.mem_flatten, List.nodup_flatten]
    at hnd
  have hwl : w ≠ l := fun h ↦ hnd.1 ⟨c.preOrderLabels, List.mem_map.mpr ⟨c, hc, rfl⟩, h ▸ hw⟩
  rw [treeRestorationDirect_node, ite_eq_right (fun h ↦ absurd h hwl)]
  have hpw : cs.Pairwise (fun a b ↦ List.Disjoint a.preOrderLabels b.preOrderLabels) :=
    List.pairwise_map.mp hnd.2.2
  have hnodup_cs : cs.Nodup := hpw.imp fun {a b} h hab ↦
    (hab ▸ h) (OrderedTree.label_mem_preOrderLabels _) (OrderedTree.label_mem_preOrderLabels _)
  rw [← List.sum_map_erase _ hc]
  have hrest : ((cs.erase c).map fun d ↦ (treeRootRestDirect (.node l cs) / treePeriodDirect d) *
      treeRestorationDirect d w).sum = 0 := List.sum_eq_zero_iff.mpr fun _ hz ↦ by
    rcases List.mem_map.mp hz with ⟨d, hd, rfl⟩
    obtain ⟨hne, hd_mem⟩ := hnodup_cs.mem_erase_iff.mp hd
    simp [treeRestorationDirect_eq_zero_of_notMem fun hwd ↦ hpw.forall hd_mem hc hne hwd hw]
  rw [hrest, Nat.add_zero]

/-- For any vertex label `w ∈ t.preOrderLabels`, `treeRestorationDirect t w` is positive. -/
theorem treeRestorationDirect_pos_of_mem {α : Type*} [DecidableEq α]
    {t : OrderedTree α} {w : α} (hw : w ∈ t.preOrderLabels) : 0 < treeRestorationDirect t w := by
  induction t with
  | node l cs ih =>
    rw [OrderedTree.mem_preOrderLabels_node_iff] at hw; rw [treeRestorationDirect_node]
    split_ifs with hwl
    · exact treeRootRestDirect_pos _
    · rcases hw with rfl | ⟨c, hc, hwc⟩
      · exact absurd rfl hwl
      · have hq := Nat.div_pos (Nat.le_of_dvd (treeRootRestDirect_pos _)
          (treePeriodDirect_dvd_treeRootRestDirect (l := l) hc)) (treePeriodDirect_pos c)
        exact lt_of_lt_of_le (Nat.mul_pos hq (ih c hc hwc))
          (List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩))

/-- Direct restoration list `[(1, R(1)), ..., (n, R(n))]` from `edges` and `root`. -/
@[expose] def directRestorationList (n : ℕ) (edges : List (ℕ × ℕ)) (root : ℕ) :
    Option (List (ℕ × ℕ)) :=
  if h : 0 < root ∧ root ≤ n then (treeArrayOfEdges n edges root).map fun T ↦
    (List.finRange n).map fun k ↦
      (k.1 + 1, treeRestorationDirect (toOrderedTree T ⟨root - 1, by omega⟩) k)
  else none
/-- Definitional characterization of `directRestorationList`. -/
theorem directRestorationList_def (n : ℕ) (edges : List (ℕ × ℕ)) (root : ℕ) :
    directRestorationList n edges root =
      if h : 0 < root ∧ root ≤ n then (treeArrayOfEdges n edges root).map fun T ↦
        (List.finRange n).map fun k ↦
          (k.1 + 1, treeRestorationDirect (toOrderedTree T ⟨root - 1, by omega⟩) k)
      else none := rfl

/-! ### 4. Verified Paper Examples (`test1`, `test2`, and Complete Binary Tree) -/

/-- Parent array for `test1` (Figure 2 / Section 4): `(4, 4, 4, 8, 6, 7, 8, 0)`. -/
@[expose] def test1Array : Fin 8 → ℕ := ![4, 4, 4, 8, 6, 7, 8, 0]
/-- Undirected edge list for `test1` (`8` vertices, root `8`). -/
@[expose] def test1Edges : List (ℕ × ℕ) :=
  [(8, 4), (8, 7), (4, 1), (4, 2), (4, 3), (7, 6), (6, 5)]
/-- Expected restoration values for `test1`. -/
@[expose] def test1RestorationExpected : List (ℕ × ℕ) :=
  [(1, 13), (2, 13), (3, 13), (4, 26), (5, 7), (6, 14), (7, 35), (8, 91)]

/-- Converting `test1Edges` with root `8` yields `test1Array`. -/
theorem treeArrayOfEdges_test1 : treeArrayOfEdges 8 test1Edges 8 = some test1Array := by
  rw [show treeArrayOfEdges 8 test1Edges 8 = some (fun k : Fin 8 ↦
    [4, 4, 4, 8, 6, 7, 8, 0].getD k.1 0) from rfl]; congr 1; funext k; fin_cases k <;> rfl
/-- The undirected graph `simpleGraphOfEdges 8 test1Edges` is a tree. -/
theorem isTree_test1 : (simpleGraphOfEdges 8 test1Edges).IsTree :=
  (treeArrayOfEdges_sound treeArrayOfEdges_test1).2.2
/-- Direct restoration calculation on `test1` reproduces the paper's output. -/
theorem directRestorationList_test1 :
    directRestorationList 8 test1Edges 8 = some test1RestorationExpected := rfl
/-- Total chips deposited across all vertices in `test1` equals `212`. -/
theorem totalChips_test1 : (test1RestorationExpected.map Prod.snd).sum = 212 := by decide

/-- Undirected edge list for the larger `26`-vertex tree (`test2`) with root `1`. -/
@[expose] def test2Edges : List (ℕ × ℕ) :=
  [(26, 22), (25, 24), (25, 23), (25, 22), (22, 15), (21, 17), (20, 19), (20, 18), (20, 17),
   (17, 16), (16, 15), (15, 1), (14, 10), (13, 12), (13, 11), (13, 10), (10, 3), (9, 5), (8, 7),
   (8, 6), (8, 5), (5, 4), (4, 3), (3, 2), (2, 1)]
/-- Expected restoration values for `test2`. -/
@[expose] def test2RestorationExpected : List (ℕ × ℕ) :=
  [(1, 27783522), (2, 10297681), (3, 3109521), (4, 1158449), (5, 365826), (6, 60971),
   (7, 60971), (8, 121942), (9, 182913), (10, 981954), (11, 163659), (12, 163659),
   (13, 327318), (14, 490977), (15, 8389602), (16, 3125538), (17, 987012), (18, 164502),
   (19, 164502), (20, 329004), (21, 493506), (22, 2649348), (23, 441558), (24, 441558),
   (25, 883116), (26, 1324674)]

/-- Converting `test2Edges` with root `1` succeeds. -/
theorem treeArrayOfEdges_test2_isSome : (treeArrayOfEdges 26 test2Edges 1).isSome = true := rfl
/-- The undirected graph `simpleGraphOfEdges 26 test2Edges` is a tree. -/
theorem isTree_test2 : (simpleGraphOfEdges 26 test2Edges).IsTree := by
  cases h : treeArrayOfEdges 26 test2Edges 1 with
  | none => have hs := treeArrayOfEdges_test2_isSome; rw [h] at hs; simp at hs
  | some T => exact (treeArrayOfEdges_sound h).2.2
/-- Direct restoration calculation on `test2` reproduces the paper's `26`-vertex output. -/
theorem directRestorationList_test2 :
    directRestorationList 26 test2Edges 1 = some test2RestorationExpected := rfl
/-- Total chips deposited across all vertices in `test2` equals `64663283` (`> 64000000`). -/
theorem totalChips_test2 : (test2RestorationExpected.map Prod.snd).sum = 64663283 ∧
    64000000 < (test2RestorationExpected.map Prod.snd).sum := by
  norm_num [test2RestorationExpected]

/-- Heap-indexed complete binary tree of height `h` starting at label `idx`. -/
@[expose] def completeBinaryTreeAux : ℕ → ℕ → OrderedTree ℕ
  | 0, idx => .node idx []
  | h + 1, idx =>
    .node idx [completeBinaryTreeAux h (2 * idx), completeBinaryTreeAux h (2 * idx + 1)]
/-- The complete binary tree of level `3` (`15` vertices, Figure 1). -/
@[expose] def completeBinaryTree3 : OrderedTree ℕ := completeBinaryTreeAux 3 1
/-- `completeBinaryTree3` has `15` vertices. -/
theorem completeBinaryTree3_nodeCount : completeBinaryTree3.nodeCount = 15 := rfl
/-- The root restoration number of `completeBinaryTree3` is `20`. -/
theorem completeBinaryTree3_rootRest : treeRootRestDirect completeBinaryTree3 = 20 := rfl
/-- The total chip count across all `15` vertices of `completeBinaryTree3` is `48`. -/
theorem completeBinaryTree3_totalChips :
    (completeBinaryTree3.preOrderLabels.map (treeRestorationDirect completeBinaryTree3)).sum =
      48 := rfl

end Papers.arxiv_2101_02572
