module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05638.Defs
import Mathlib.Tactic.Linarith
import Papers.arxiv_2106_05638.Geometry

/-!
# Rooted Trees, Chip Placement (`lemma:chips`), and Problem 2 to Problem 1 Reduction

Formalizes Lemma `lemma:chips` (`main.tex:280-289`), constructs brute-force comparison-based
algorithms witnessing nonemptiness of `optParticipating` and `optPairs`, and proves the
zero-overhead reduction `optParticipating S + |visibleRedBluePairs S| ≤ optPairs S`.

## Main definitions

- `RootedTree`: finite rooted ordered trees with paths `List ℕ`.
- `brutePairsAlg`: correct comparison-based algorithm for Problem 2.
- `pairsToPartAlg`: zero-overhead conversion from Problem 2 to Problem 1.

## Main results

- `lemma_chips` (`lemma:chips`, `main.tex:280-289`): total chip-to-leaf distance is at most
  `c * (T.numNodes - 1)`.
- `exists_correct_participating_alg`, `exists_correct_pairs_alg`.
- `optParticipating_add_pairs_le_optPairs`: `optParticipating S + h ≤ optPairs S`.
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib

/-! ### Rooted trees and Lemma `lemma:chips` (main.tex:280-289) -/

/-- A finite rooted ordered tree, where each node carries a list of child subtrees. -/
inductive RootedTree : Type where
  /-- A tree node with ordered children `children`. -/
  | node (children : List RootedTree) : RootedTree

mutual
  /-- Number of nodes in a `RootedTree`. -/
  @[expose] def RootedTree.numNodes : RootedTree → ℕ
    | .node cs => 1 + RootedTree.numNodesList cs

  /-- Sum of node counts across a list of sibling `RootedTree`s. -/
  @[expose] def RootedTree.numNodesList : List RootedTree → ℕ
    | [] => 0
    | c :: cs => c.numNodes + RootedTree.numNodesList cs
end

private theorem numNodesList_eq_sum (cs : List RootedTree) :
    RootedTree.numNodesList cs = (cs.map RootedTree.numNodes).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [RootedTree.numNodesList, ih]

/-- Node count of `.node cs` equals `1 + ∑ c ∈ cs, c.numNodes`. -/
theorem RootedTree.numNodes_node (cs : List RootedTree) :
    (RootedTree.node cs).numNodes = 1 + (cs.map RootedTree.numNodes).sum := by
  rw [RootedTree.numNodes, numNodesList_eq_sum]

/-- Every `RootedTree` has at least one node. -/
theorem RootedTree.one_le_numNodes (T : RootedTree) : 1 ≤ T.numNodes := by
  cases T with
  | node cs => rw [numNodes_node]; omega

/-- Subtree rooted at path `p : List ℕ` inside `T`, or `none` if `p` is invalid. -/
@[expose] def RootedTree.subtree : RootedTree → List ℕ → Option RootedTree
  | T, [] => some T
  | .node cs, k :: ps =>
      match cs[k]? with
      | none => none
      | some c => c.subtree ps

/-- Path `p : List ℕ` addresses a node of `T`. -/
@[expose] def RootedTree.ValidPos (T : RootedTree) (p : List ℕ) : Prop :=
  (T.subtree p).isSome

/-- Path `p : List ℕ` addresses a leaf of `T`. -/
@[expose] def RootedTree.IsLeaf (T : RootedTree) (p : List ℕ) : Prop :=
  T.subtree p = some (.node [])

/-- Every `RootedTree` contains at least one leaf path. -/
theorem RootedTree.exists_leaf : ∀ (T : RootedTree), ∃ L : List ℕ, T.IsLeaf L := by
  intro T
  suffices ∀ n (T : RootedTree), T.numNodes ≤ n → ∃ L : List ℕ, T.IsLeaf L from
    this T.numNodes T le_rfl
  intro n
  induction n with
  | zero => intro T h; exact absurd (T.one_le_numNodes.trans h) (by decide)
  | succ n ih =>
    intro T hT
    cases T with
    | node cs =>
      cases cs with
      | nil => exact ⟨[], rfl⟩
      | cons c rest =>
        rw [numNodes_node, List.map_cons, List.sum_cons] at hT
        obtain ⟨L, hL⟩ := ih c (by omega)
        exact ⟨0 :: L, by simpa [RootedTree.IsLeaf, RootedTree.subtree] using hL⟩

/-- Every valid path in `T` has length at most `T.numNodes - 1`. -/
theorem RootedTree.length_le_numNodes_sub_one :
    ∀ {T : RootedTree} {p : List ℕ}, T.ValidPos p → p.length ≤ T.numNodes - 1 := by
  intro T p hp
  suffices ∀ n (T : RootedTree) (p : List ℕ), T.numNodes ≤ n → T.ValidPos p →
      p.length ≤ T.numNodes - 1 from this T.numNodes T p le_rfl hp
  intro n
  induction n with
  | zero => intro T _ h _; exact absurd (T.one_le_numNodes.trans h) (by decide)
  | succ n ih =>
    intro T p hT hp
    cases T with
    | node cs =>
      cases p with
      | nil => simp
      | cons k ps =>
        simp only [RootedTree.ValidPos, RootedTree.subtree] at hp
        cases hget : cs[k]? with
        | none => simp [hget] at hp
        | some c =>
          simp only [hget] at hp
          have hcMem : c ∈ cs := List.mem_of_getElem? hget
          have hcle : c.numNodes ≤ (cs.map RootedTree.numNodes).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hcMem)
          rw [numNodes_node] at hT ⊢
          have hps := ih c ps (by omega) hp
          have hcpos := c.one_le_numNodes
          simp only [List.length_cons]
          omega

/-- **Lemma `lemma:chips`** (`main.tex:280-289`): If chips are placed on nodes of a rooted tree `T`
such that every chip lies on the root-to-leaf path of its associated leaf and every root-to-leaf
path carries at most `c` chips, then the sum of chip-to-leaf distances is at most
`c * (T.numNodes - 1)`. -/
theorem lemma_chips {ι : Type*} (T : RootedTree) (c : ℕ) (chips : Finset ι)
    (pos leaf : ι → List ℕ)
    (hvalid : ∀ x ∈ chips, T.ValidPos (pos x) ∧ T.IsLeaf (leaf x) ∧ pos x <+: leaf x)
    (hcap : ∀ L : List ℕ, T.IsLeaf L → (chips.filter (fun x ↦ pos x <+: L)).card ≤ c) :
    ∑ x ∈ chips, ((leaf x).length - (pos x).length) ≤ c * (T.numNodes - 1) := by
  classical
  suffices ∀ m (T : RootedTree) (c : ℕ) (chips : Finset ι) (pos leaf : ι → List ℕ),
      T.numNodes ≤ m →
      (∀ x ∈ chips, T.ValidPos (pos x) ∧ T.IsLeaf (leaf x) ∧ pos x <+: leaf x) →
      (∀ L : List ℕ, T.IsLeaf L → (chips.filter (fun x ↦ pos x <+: L)).card ≤ c) →
      ∑ x ∈ chips, ((leaf x).length - (pos x).length) ≤ c * (T.numNodes - 1) from
    this T.numNodes T c chips pos leaf le_rfl hvalid hcap
  intro m
  induction m with
  | zero => intro T _ _ _ _ h _ _; exact absurd (T.one_le_numNodes.trans h) (by decide)
  | succ m ih =>
    intro T c chips pos leaf hTm hvalid hcap
    cases T with
    | node cs =>
      cases cs with
      | nil =>
        have hzero : ∀ x ∈ chips, (leaf x).length - (pos x).length = 0 := by
          intro x hx
          have hL := (hvalid x hx).2.1
          cases hleaf : leaf x with
          | nil => simp
          | cons k ps => simp [RootedTree.IsLeaf, RootedTree.subtree, hleaf] at hL
        rw [Finset.sum_eq_zero hzero]
        exact Nat.zero_le _
      | cons c0 rest =>
        let cs := c0 :: rest
        let T := RootedTree.node cs
        let chipsRoot := chips.filter (fun x ↦ pos x = [])
        let chipsSub := chips.filter (fun x ↦ pos x ≠ [])
        have hsplit : ∑ x ∈ chips, ((leaf x).length - (pos x).length) =
            (∑ x ∈ chipsRoot, ((leaf x).length - (pos x).length)) +
            (∑ x ∈ chipsSub, ((leaf x).length - (pos x).length)) := by
          have := (Finset.sum_filter_add_sum_filter_not chips (fun x ↦ pos x = [])
            (fun x ↦ (leaf x).length - (pos x).length)).symm
          simpa only [chipsRoot, chipsSub] using this
        obtain ⟨L0, hL0⟩ := T.exists_leaf
        have hcr_le : chipsRoot.card ≤ c := by
          calc chipsRoot.card
              ≤ (chips.filter (fun x ↦ pos x <+: L0)).card := by
                refine Finset.card_le_card fun x hx ↦ ?_
                have hx' := Finset.mem_filter.mp hx
                exact Finset.mem_filter.mpr ⟨hx'.1, hx'.2 ▸ List.nil_prefix⟩
            _ ≤ c := hcap L0 hL0
        have hroot_sum : ∑ x ∈ chipsRoot, ((leaf x).length - (pos x).length) ≤
            chipsRoot.card * (T.numNodes - 1) := by
          calc ∑ x ∈ chipsRoot, ((leaf x).length - (pos x).length)
              ≤ ∑ _x ∈ chipsRoot, (T.numNodes - 1) := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                have hx' := Finset.mem_filter.mp hx
                have hleaf : T.subtree (leaf x) = some (.node []) := (hvalid x hx'.1).2.1
                have hLvalid : T.ValidPos (leaf x) := by simp [RootedTree.ValidPos, hleaf]
                have hlen := T.length_le_numNodes_sub_one hLvalid
                omega
            _ = chipsRoot.card * (T.numNodes - 1) := by simp
        let idxOf (x : ι) : ℕ := (pos x).headD cs.length
        have hsub_idx : ∀ x ∈ chipsSub, idxOf x < cs.length := by
          intro x hx
          have hx' := Finset.mem_filter.mp hx
          have hv := (hvalid x hx'.1).1
          cases hp : pos x with
          | nil => exact absurd hp hx'.2
          | cons k ps =>
            simp only [idxOf, hp, List.headD_cons]
            simp only [RootedTree.ValidPos, RootedTree.subtree, hp] at hv
            by_contra hge
            have hnone : cs[k]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
            change (match cs[k]? with | none => none | some c => c.subtree ps).isSome = true at hv
            rw [hnone] at hv
            exact Bool.false_ne_true hv
        let chipsK (k : Fin cs.length) : Finset ι := chipsSub.filter (fun x ↦ idxOf x = k.1)
        have hsub_part : ∑ x ∈ chipsSub, ((leaf x).length - (pos x).length) =
            ∑ k : Fin cs.length, ∑ x ∈ chipsK k, ((leaf x).length - (pos x).length) := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, chipsK, Finset.mem_filter]
            constructor
            · intro hx; exact ⟨⟨idxOf x, hsub_idx x hx⟩, hx, rfl⟩
            · rintro ⟨_, hx, _⟩; exact hx
          · intro a _ b _ hab
            simp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hxa hxb
            have ha := (Finset.mem_filter.mp hxa).2
            have hb := (Finset.mem_filter.mp hxb).2
            exact hab (Fin.ext (ha.symm.trans hb))
        have hK_bound : ∀ k : Fin cs.length,
            ∑ x ∈ chipsK k, ((leaf x).length - (pos x).length) ≤
              (c - chipsRoot.card) * (cs[k.1].numNodes - 1) := by
          intro k
          let ck := cs[k.1]
          have hck_mem : ck ∈ cs := List.getElem_mem k.2
          have hck_sum : ck.numNodes ≤ (cs.map RootedTree.numNodes).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hck_mem)
          have hck_le_m : ck.numNodes ≤ m := by
            have hT' : (RootedTree.node cs).numNodes ≤ m + 1 := hTm
            rw [RootedTree.numNodes_node] at hT'
            omega
          have htail_len : ∀ x ∈ chipsK k,
              (leaf x).length - (pos x).length = (leaf x).tail.length - (pos x).tail.length := by
            intro x hx
            have hx' := Finset.mem_filter.mp hx
            have hxs := Finset.mem_filter.mp hx'.1
            have hpref := (hvalid x hxs.1).2.2
            cases hp : pos x with
            | nil => exact absurd hp hxs.2
            | cons a ps =>
              rw [hp] at hpref
              cases hl : leaf x with
              | nil => simp [hl] at hpref
              | cons b ls => simp
          rw [Finset.sum_congr rfl htail_len]
          refine ih ck (c - chipsRoot.card) (chipsK k) (fun x ↦ (pos x).tail)
            (fun x ↦ (leaf x).tail) hck_le_m ?_ ?_
          · intro x hx
            have hx' := Finset.mem_filter.mp hx
            have hxs := Finset.mem_filter.mp hx'.1
            obtain ⟨hv, hl, hp⟩ := hvalid x hxs.1
            cases hpx : pos x with
            | nil => exact absurd hpx hxs.2
            | cons a ps =>
              have hak : a = k.1 := by simpa [idxOf, hpx] using hx'.2
              subst hak
              rw [hpx] at hv hp
              cases hlx : leaf x with
              | nil => simp [hlx] at hp
              | cons b ls =>
                rw [hlx] at hl hp
                rcases hp with ⟨t, ht⟩
                simp only [List.cons_append, List.cons.injEq] at ht
                have hba : k.1 = b := ht.1
                subst hba
                have hget : cs[k.1]? = some ck := List.getElem?_eq_getElem k.2
                simp only [RootedTree.ValidPos, RootedTree.IsLeaf, RootedTree.subtree]
                  at hv hl
                change (match cs[k.1]? with | none => none | some c => c.subtree ps).isSome = true
                  at hv
                change (match cs[k.1]? with | none => none | some c => c.subtree ls) =
                  some (.node []) at hl
                rw [hget] at hv hl
                exact ⟨hv, hl, ⟨t, ht.2⟩⟩
          · intro L hL
            have hget : cs[k.1]? = some ck := List.getElem?_eq_getElem k.2
            have hkL : T.IsLeaf (k.1 :: L) := by
              simpa [RootedTree.IsLeaf, RootedTree.subtree, T, hget] using hL
            have hdisj : Disjoint chipsRoot ((chipsK k).filter (fun x ↦ (pos x).tail <+: L)) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              have h1 := (Finset.mem_filter.mp hx1).2
              have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1
              exact (Finset.mem_filter.mp h2).2 h1
            have hsubU : chipsRoot ∪ (chipsK k).filter (fun x ↦ (pos x).tail <+: L) ⊆
                chips.filter (fun x ↦ pos x <+: k.1 :: L) := by
              intro x hx
              rcases Finset.mem_union.mp hx with h1 | h2
              · have h1' := Finset.mem_filter.mp h1
                exact Finset.mem_filter.mpr ⟨h1'.1, h1'.2 ▸ List.nil_prefix⟩
              · have h2' := Finset.mem_filter.mp h2
                have h2k := Finset.mem_filter.mp h2'.1
                have h2s := Finset.mem_filter.mp h2k.1
                refine Finset.mem_filter.mpr ⟨h2s.1, ?_⟩
                cases hpx : pos x with
                | nil => exact absurd hpx h2s.2
                | cons a ps =>
                  have hak : a = k.1 := by simpa [idxOf, hpx] using h2k.2
                  subst hak
                  rw [hpx] at h2'
                  exact List.cons_prefix_cons.mpr ⟨rfl, h2'.2⟩
            have hcardU := Finset.card_le_card hsubU
            rw [Finset.card_union_of_disjoint hdisj] at hcardU
            have hcapk := hcap (k.1 :: L) hkL
            omega
        have hsum_children :
            ∑ k : Fin cs.length, (c - chipsRoot.card) * (cs[k.1].numNodes - 1) ≤
              (c - chipsRoot.card) * (T.numNodes - 1) := by
          have hle1 : ∑ k : Fin cs.length, (c - chipsRoot.card) * (cs[k.1].numNodes - 1) ≤
              (c - chipsRoot.card) * ∑ k : Fin cs.length, cs[k.1].numNodes := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          have hfin_sum : (∑ k : Fin cs.length, cs[k.1].numNodes) =
              (cs.map RootedTree.numNodes).sum := by
            have hlist : ∀ (l : List RootedTree),
                (∑ k : Fin l.length, l[k.1].numNodes) = (l.map RootedTree.numNodes).sum := by
              intro l
              induction l with
              | nil => simp
              | cons a as iha =>
                change (∑ k : Fin (as.length + 1), (a :: as)[k.1].numNodes) = _
                rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← iha]
                simp
            exact hlist cs
          have hTnodes : T.numNodes - 1 = (cs.map RootedTree.numNodes).sum := by
            dsimp only [T]; rw [RootedTree.numNodes_node]; omega
          rw [hfin_sum, ← hTnodes] at hle1
          exact hle1
        have hsub_le : ∑ x ∈ chipsSub, ((leaf x).length - (pos x).length) ≤
            (c - chipsRoot.card) * (T.numNodes - 1) := by
          rw [hsub_part]
          exact le_trans (Finset.sum_le_sum fun k _ ↦ hK_bound k) hsum_children
        have htot : chipsRoot.card * (T.numNodes - 1) + (c - chipsRoot.card) * (T.numNodes - 1) =
            c * (T.numNodes - 1) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hcr_le]
        dsimp only [T, cs] at hroot_sum hsub_le htot
        omega

/-! ### Brute-force comparison algorithms and Problem 2 to Problem 1 reduction -/

/-- Decides in `FreeM (CompOp n)` whether point `k` lies strictly inside `OpenSpanBox (σ i) (σ j)`
under general position (for `k ≠ i` and `k ≠ j`). -/
private def bruteInOpenBoxM {n : ℕ} (xLo xHi yLo yHi k : Fin n) : FreeM (CompOp n) Bool := do
  let b1 ← FreeM.lift (CompOp.cmpX xLo k)
  let b2 ← FreeM.lift (CompOp.cmpX k xHi)
  let b3 ← FreeM.lift (CompOp.cmpY yLo k)
  let b4 ← FreeM.lift (CompOp.cmpY k yHi)
  pure (b1 && b2 && b3 && b4)

/-- Checks over a list `ks` whether no `k ∈ ks` (distinct from `i, j`) lies in the open box. -/
private def bruteNoneInBoxM {n : ℕ} (i j xLo xHi yLo yHi : Fin n) :
    List (Fin n) → FreeM (CompOp n) Bool
  | [] => pure true
  | k :: ks => do
      if k = i ∨ k = j then
        bruteNoneInBoxM i j xLo xHi yLo yHi ks
      else
        let inside ← bruteInOpenBoxM xLo xHi yLo yHi k
        if inside then pure false else bruteNoneInBoxM i j xLo xHi yLo yHi ks

/-- Decides `VisibleIn S (σ i) (σ j)` in `FreeM (CompOp n)` for distinct indices `i ≠ j`. -/
private def bruteVisibleM {n : ℕ} (i j : Fin n) : FreeM (CompOp n) Bool := do
  if i = j then pure false
  else
    let xij ← FreeM.lift (CompOp.cmpX i j)
    let yij ← FreeM.lift (CompOp.cmpY i j)
    let xLo := cond xij i j
    let xHi := cond xij j i
    let yLo := cond yij i j
    let yHi := cond yij j i
    bruteNoneInBoxM i j xLo xHi yLo yHi (List.finRange n)

/-- Collects all visible red-blue pairs from a candidate pair list. -/
private def bruteCollectPairsM {n : ℕ} (col : Fin n → Color) :
    List (Fin n × Fin n) → FreeM (CompOp n) (Finset (Fin n × Fin n))
  | [] => pure ∅
  | (i, j) :: rest => do
      let acc ← bruteCollectPairsM col rest
      if col i = .red ∧ col j = .blue then
        let vis ← bruteVisibleM i j
        pure (if vis = true then insert (i, j) acc else acc)
      else
        pure acc

/-- Brute-force `O(n^3)` comparison-based algorithm for Problem 2 (visible red-blue pairs). -/
def brutePairsAlg : CompAlg (fun n ↦ Finset (Fin n × Fin n)) :=
  fun n col ↦
    bruteCollectPairsM col
      ((List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ (i, j))

private theorem bruteVisibleM_eval {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) (i j : Fin n) :
    (bruteVisibleM i j).eval (compOracle σ) = true ↔ VisibleIn S (σ i) (σ j) := by
  classical
  by_cases hij : i = j
  · subst hij
    simp [bruteVisibleM, visibleIn_iff]
  · unfold bruteVisibleM
    simp only [hij, ↓reduceIte, FreeM.eval_bind, FreeM.eval_lift]
    set xij : Bool := compOracle σ (CompOp.cmpX i j)
    set yij : Bool := compOracle σ (CompOp.cmpY i j)
    set xLo := cond xij i j
    set xHi := cond xij j i
    set yLo := cond yij i j
    set yHi := cond yij j i
    have hxLo : (σ xLo).x = min (σ i).x (σ j).x := by
      dsimp only [xLo, xij]; rw [compOracle_cmpX]
      by_cases h : (σ i).x ≤ (σ j).x
      · simp [h]
      · simp [h, min_eq_right (le_of_not_ge h)]
    have hxHi : (σ xHi).x = max (σ i).x (σ j).x := by
      dsimp only [xHi, xij]; rw [compOracle_cmpX]
      by_cases h : (σ i).x ≤ (σ j).x
      · simp [h]
      · simp [h, max_eq_left (le_of_not_ge h)]
    have hyLo : (σ yLo).y = min (σ i).y (σ j).y := by
      dsimp only [yLo, yij]; rw [compOracle_cmpY]
      by_cases h : (σ i).y ≤ (σ j).y
      · simp [h]
      · simp [h, min_eq_right (le_of_not_ge h)]
    have hyHi : (σ yHi).y = max (σ i).y (σ j).y := by
      dsimp only [yHi, yij]; rw [compOracle_cmpY]
      by_cases h : (σ i).y ≤ (σ j).y
      · simp [h]
      · simp [h, max_eq_left (le_of_not_ge h)]
    have hin_iff : ∀ k : Fin n, k ≠ i → k ≠ j →
        ((bruteInOpenBoxM xLo xHi yLo yHi k).eval (compOracle σ) = true ↔
          OpenSpanBox (σ i) (σ j) (σ k)) := by
      intro k hki hkj
      have hkLoX : k ≠ xLo := by dsimp only [xLo]; cases xij <;> assumption
      have hkHiX : k ≠ xHi := by dsimp only [xHi]; cases xij <;> assumption
      have hkLoY : k ≠ yLo := by dsimp only [yLo]; cases yij <;> assumption
      have hkHiY : k ≠ yHi := by dsimp only [yHi]; cases yij <;> assumption
      have hne1 := (hgp _ (hperm.mem xLo) _ (hperm.mem k) (hperm.1.ne hkLoX.symm)).1
      have hne2 := (hgp _ (hperm.mem k) _ (hperm.mem xHi) (hperm.1.ne hkHiX)).1
      have hne3 := (hgp _ (hperm.mem yLo) _ (hperm.mem k) (hperm.1.ne hkLoY.symm)).2
      have hne4 := (hgp _ (hperm.mem k) _ (hperm.mem yHi) (hperm.1.ne hkHiY)).2
      simp only [bruteInOpenBoxM, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure,
        compOracle_cmpX, compOracle_cmpY, Bool.and_eq_true, decide_eq_true_eq, openSpanBox_iff,
        ← hxLo, ← hxHi, ← hyLo, ← hyHi]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦
          ⟨lt_of_le_of_ne h1 hne1, lt_of_le_of_ne h2 hne2,
            lt_of_le_of_ne h3 hne3, lt_of_le_of_ne h4 hne4⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1.le, h2.le⟩, h3.le⟩, h4.le⟩⟩
    have hloop : ∀ ks : List (Fin n),
        (bruteNoneInBoxM i j xLo xHi yLo yHi ks).eval (compOracle σ) = true ↔
          ∀ k ∈ ks, k ≠ i → k ≠ j → ¬OpenSpanBox (σ i) (σ j) (σ k) := by
      intro ks
      induction ks with
      | nil => simp [bruteNoneInBoxM]
      | cons k ks ih =>
        unfold bruteNoneInBoxM
        by_cases hkj : k = i ∨ k = j
        · simp only [hkj, ↓reduceIte, ih]
          constructor
          · intro h x hx hxi hxj
            rcases List.mem_cons.mp hx with rfl | hmem
            · rcases hkj with rfl | rfl <;> contradiction
            · exact h x hmem hxi hxj
          · intro h x hx hxi hxj
            exact h x (List.mem_cons_of_mem _ hx) hxi hxj
        · push Not at hkj
          have hki : k ≠ i := hkj.1
          have hkj' : k ≠ j := hkj.2
          have hnot : ¬(k = i ∨ k = j) := fun h ↦ h.elim hki hkj'
          simp only [hnot, ↓reduceIte, FreeM.eval_bind]
          cases hval : (bruteInOpenBoxM xLo xHi yLo yHi k).eval (compOracle σ)
          · simp only [Bool.false_eq_true, ↓reduceIte, ih]
            constructor
            · intro h x hx hxi hxj
              rcases List.mem_cons.mp hx with rfl | hmem
              · intro hbox
                have := (hin_iff x hxi hxj).mpr hbox
                rw [hval] at this; exact Bool.false_ne_true this
              · exact h x hmem hxi hxj
            · intro h x hx hxi hxj
              exact h x (List.mem_cons_of_mem _ hx) hxi hxj
          · simp only [↓reduceIte, FreeM.eval_pure, Bool.false_eq_true, false_iff, not_forall,
              not_not]
            exact ⟨k, List.mem_cons_self, hki, hkj', (hin_iff k hki hkj').mp hval⟩
    rw [hloop]
    constructor
    · intro h
      refine ⟨hperm.mem i, hperm.mem j, hperm.1.ne hij, fun r hrS hbox ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Set.mem_range.mp (hperm.2.symm ▸ Finset.mem_coe.mpr hrS)
      have hki : k ≠ i := fun heq ↦ by
        subst heq
        rcases le_total (σ k).x (σ j).x with hle | hle
        · linarith [min_eq_left hle, hbox.1]
        · linarith [max_eq_left hle, hbox.2.1]
      have hkj : k ≠ j := fun heq ↦ by
        subst heq
        rcases le_total (σ i).x (σ k).x with hle | hle
        · linarith [max_eq_right hle, hbox.2.1]
        · linarith [min_eq_right hle, hbox.1]
      exact h k (List.mem_finRange k) hki hkj hbox
    · intro hvis k _ _ _ hbox
      exact hvis.2.2.2 (σ k) (hperm.mem k) hbox

/-- The brute-force pairs algorithm is correct on all non-degenerate inputs. -/
theorem brutePairsAlg_isCorrect : brutePairsAlg.IsCorrectPairs := by
  intro n σ S hgp hperm i j
  have hcollect : ∀ ps : List (Fin n × Fin n),
      (i, j) ∈ (bruteCollectPairsM (fun k ↦ (σ k).color) ps).eval (compOracle σ) ↔
        (i, j) ∈ ps ∧ (σ i).color = .red ∧ (σ j).color = .blue ∧ VisibleIn S (σ i) (σ j) := by
    intro ps
    induction ps with
    | nil => simp [bruteCollectPairsM]
    | cons p rest ih =>
      rcases p with ⟨a, b⟩
      unfold bruteCollectPairsM
      rw [FreeM.eval_bind]
      by_cases hcol : (σ a).color = .red ∧ (σ b).color = .blue
      · simp only [hcol, and_self, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
        cases hvis : (bruteVisibleM a b).eval (compOracle σ)
        · simp only [Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
          constructor
          · rintro ⟨hmem, h1, h2, h3⟩; exact ⟨Or.inr hmem, h1, h2, h3⟩
          · rintro ⟨hEq | hmem, h1, h2, h3⟩
            · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              have := (bruteVisibleM_eval hgp hperm i j).mpr h3
              rw [hvis] at this; exact (Bool.false_ne_true this).elim
            · exact ⟨hmem, h1, h2, h3⟩
        · simp only [↓reduceIte, Finset.mem_insert, ih, List.mem_cons]
          have hv : VisibleIn S (σ a) (σ b) := (bruteVisibleM_eval hgp hperm a b).mp hvis
          constructor
          · rintro (hEq | ⟨hmem, h1, h2, h3⟩)
            · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact ⟨Or.inl rfl, hcol.1, hcol.2, hv⟩
            · exact ⟨Or.inr hmem, h1, h2, h3⟩
          · rintro ⟨hEq | hmem, h1, h2, h3⟩
            · exact Or.inl hEq
            · exact Or.inr ⟨hmem, h1, h2, h3⟩
      · simp only [hcol, ↓reduceIte, FreeM.eval_pure, ih, List.mem_cons]
        constructor
        · rintro ⟨hmem, h1, h2, h3⟩; exact ⟨Or.inr hmem, h1, h2, h3⟩
        · rintro ⟨hEq | hmem, h1, h2, h3⟩
          · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact absurd ⟨h1, h2⟩ hcol
          · exact ⟨hmem, h1, h2, h3⟩
  change (i, j) ∈ (bruteCollectPairsM _ _).eval (compOracle σ) ↔ _
  rw [hcollect]
  simp

/-- Converts any visible-pair reporting algorithm into a participating-point reporting algorithm
with identical query trace and zero additional queries. -/
def pairsToPartAlg (A : CompAlg (fun n ↦ Finset (Fin n × Fin n))) :
    CompAlg (fun n ↦ Finset (Fin n)) :=
  fun n col ↦ (A n col).map (fun pairs ↦ pairs.image Prod.fst ∪ pairs.image Prod.snd)

private theorem freeM_countQueries_map {Op : Type → Type} {α β : Type}
    (oracle : {ι : Type} → Op ι → ι) (f : α → β) (m : FreeM Op α) :
    (m.map f).countQueries oracle = m.countQueries oracle := by
  induction m with
  | pure a => rfl
  | lift_bind op cont ih =>
    change FreeM.countQueries oracle (FreeM.lift op >>= fun x ↦ (cont x).map f) =
      FreeM.countQueries oracle (FreeM.lift op >>= cont)
    rw [FreeM.countQueries_liftBind, FreeM.countQueries_liftBind, ih]

private theorem freeM_eval_map {Op : Type → Type} {α β : Type}
    (oracle : {ι : Type} → Op ι → ι) (f : α → β) (m : FreeM Op α) :
    (m.map f).eval oracle = f (m.eval oracle) := by
  induction m with
  | pure a => rfl
  | lift_bind op cont ih =>
    change FreeM.eval oracle (FreeM.lift op >>= fun x ↦ (cont x).map f) =
      f (FreeM.eval oracle (FreeM.lift op >>= cont))
    rw [FreeM.eval_liftBind, FreeM.eval_liftBind, ih]

/-- `pairsToPartAlg` preserves correctness. -/
theorem pairsToPartAlg_isCorrect {A : CompAlg (fun n ↦ Finset (Fin n × Fin n))}
    (hA : A.IsCorrectPairs) : (pairsToPartAlg A).IsCorrectParticipating := by
  intro n σ S hgp hperm k
  change k ∈ ((A n _).map _).eval (compOracle σ) ↔ _
  rw [freeM_eval_map]
  simp only [Finset.mem_union, Finset.mem_image, Prod.exists]
  constructor
  · rintro (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · rcases (hA σ S hgp hperm a b).mp hab with ⟨h1, h2, hvis⟩
      exact ⟨hperm.mem a, σ b, hperm.mem b, by rw [h1, h2]; decide, hvis⟩
    · rcases (hA σ S hgp hperm a b).mp hab with ⟨h1, h2, hvis⟩
      exact ⟨hperm.mem b, σ a, hperm.mem a, by rw [h1, h2]; decide, hvis.symm⟩
  · rintro ⟨_, q, hqS, hqcol, hvis⟩
    obtain ⟨j, rfl⟩ := Set.mem_range.mp (hperm.2.symm ▸ Finset.mem_coe.mpr hqS)
    cases hc : (σ k).color
    · have hjc : (σ j).color = .blue := by
        cases h2 : (σ j).color
        · exact absurd (hc.trans h2.symm) hqcol.symm
        · rfl
      exact Or.inl ⟨k, j, (hA σ S hgp hperm k j).mpr ⟨hc, hjc, hvis⟩, rfl⟩
    · have hjc : (σ j).color = .red := by
        cases h2 : (σ j).color
        · rfl
        · exact absurd (hc.trans h2.symm) hqcol.symm
      exact Or.inr ⟨j, k, (hA σ S hgp hperm j k).mpr ⟨hjc, hc, hvis.symm⟩, rfl⟩

/-- `pairsToPartAlg A` performs the exact same number of steps as `A`. -/
theorem pairsToPartAlg_steps (A : CompAlg (fun n ↦ Finset (Fin n × Fin n)))
    {n : ℕ} (σ : Fin n → ColoredPoint) :
    (pairsToPartAlg A).steps σ = A.steps σ :=
  freeM_countQueries_map (compOracle σ) _ (A n (fun i ↦ (σ i).color))

/-- Existence of a correct comparison-based algorithm for Problem 2. -/
theorem exists_correct_pairs_alg :
    ∃ A : CompAlg (fun n ↦ Finset (Fin n × Fin n)), A.IsCorrectPairs :=
  ⟨brutePairsAlg, brutePairsAlg_isCorrect⟩

/-- Existence of a correct comparison-based algorithm for Problem 1. -/
theorem exists_correct_participating_alg :
    ∃ A : CompAlg (fun n ↦ Finset (Fin n)), A.IsCorrectParticipating :=
  ⟨pairsToPartAlg brutePairsAlg, pairsToPartAlg_isCorrect brutePairsAlg_isCorrect⟩

/-- The cardinality of a correct Problem 2 algorithm's output equals `|visibleRedBluePairs S|`. -/
theorem CompAlg.eval_card_eq_visibleRedBluePairs
    {A : CompAlg (fun n ↦ Finset (Fin n × Fin n))} (hA : A.IsCorrectPairs)
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S)
    {σ : Fin S.card → ColoredPoint} (hperm : IsPermutationOf σ S) :
    (A.eval σ).card = (visibleRedBluePairs S).card := by
  classical
  refine Finset.card_bij (fun p _ ↦ (σ p.1, σ p.2)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    rcases (hA σ S hgp hperm i j).mp hij with ⟨h1, h2, hvis⟩
    exact (mem_visibleRedBluePairs_iff S (σ i, σ j)).mpr ⟨h1, h2, hvis⟩
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    exact Prod.ext (hperm.1 h1) (hperm.1 h2)
  · rintro ⟨p, q⟩ hpq
    rcases (mem_visibleRedBluePairs_iff S (p, q)).mp hpq with ⟨h1, h2, hvis⟩
    obtain ⟨i, rfl⟩ := Set.mem_range.mp (hperm.2.symm ▸ Finset.mem_coe.mpr hvis.1)
    obtain ⟨j, rfl⟩ := Set.mem_range.mp (hperm.2.symm ▸ Finset.mem_coe.mpr hvis.2.1)
    exact ⟨(i, j), (hA σ S hgp hperm i j).mpr ⟨h1, h2, hvis⟩, rfl⟩

/-- Optimal pair-reporting runtime is at least `optParticipating S + |visibleRedBluePairs S|`. -/
theorem optParticipating_add_pairs_le_optPairs {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) :
    optParticipating S + (visibleRedBluePairs S).card ≤ optPairs S := by
  refine le_optPairs exists_correct_pairs_alg fun A hA ↦ ?_
  let B := pairsToPartAlg A
  have hB : B.IsCorrectParticipating := pairsToPartAlg_isCorrect hA
  have hoptB : optParticipating S ≤ B.maxRuntimeParticipating S :=
    optParticipating_le B hB S
  have hB_le : B.maxRuntimeParticipating S + (visibleRedBluePairs S).card ≤ A.maxRuntimePairs S
      := by
    obtain ⟨σ₀, hσ₀⟩ := exists_isPermutationOf S
    have hle : B.maxRuntimeParticipating S ≤ A.maxRuntimePairs S - (visibleRedBluePairs S).card
        := by
      refine B.maxRuntimeParticipating_le fun σ hperm ↦ ?_
      have hrt := A.runtimePairs_le_maxRuntime hperm
      have hcard := A.eval_card_eq_visibleRedBluePairs hA hgp hperm
      have hst := pairsToPartAlg_steps A σ
      dsimp only [B]
      rw [CompAlg.runtimeParticipating_eq]
      rw [CompAlg.runtimePairs_eq] at hrt
      omega
    have hge : (visibleRedBluePairs S).card ≤ A.maxRuntimePairs S := by
      have hrt := A.runtimePairs_le_maxRuntime hσ₀
      have hcard := A.eval_card_eq_visibleRedBluePairs hA hgp hσ₀
      rw [CompAlg.runtimePairs_eq] at hrt
      omega
    omega
  omega

@[simp] theorem RootedTree.subtree_nil (T : RootedTree) : T.subtree [] = some T := rfl
@[simp] theorem RootedTree.subtree_cons (cs : List RootedTree) (k : ℕ) (ps : List ℕ) :
    (RootedTree.node cs).subtree (k :: ps) =
      match cs[k]? with | none => none | some c => c.subtree ps := rfl
theorem RootedTree.validPos_iff (T : RootedTree) (p : List ℕ) :
    T.ValidPos p ↔ (T.subtree p).isSome := Iff.rfl
theorem RootedTree.isLeaf_iff (T : RootedTree) (p : List ℕ) :
    T.IsLeaf p ↔ T.subtree p = some (.node []) := Iff.rfl

end Papers.arxiv_2106_05638
