module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis S. Xezonakis, Svoronos Leivadaros,
   "N-ary Huffman Encoding Using High-Degree Trees -- A Performance Comparison",
   arXiv:2105.07073, https://arxiv.org/abs/2105.07073. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.Optimality
public import Papers.arxiv_2105_07073.NaryTree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# N-ary Huffman Greedy-Choice Optimality and Placeholder Pruning

Generalizes the greedy-choice exchange and cherry-contraction proof of
`CslibFrontier.Algorithms.Lean.Huffman.Optimality` to arbitrary full `n`-ary trees (`n ≥ 2`),
proving:

1. `IsNaryHuffmanBuild.weightedPathLength_le`: any `n`-ary Huffman merge tree minimizes
   `weightedPathLength w` over all full `n`-ary trees with the same leaf multiset.
2. `exists_minimal_placeholders_wpl_le`: any full `n`-ary tree with excess zero-weight
   placeholder leaves (`≥ n - 1`) can be pruned down to the exact minimal placeholder count
   `NaryTree.placeholderCount n syms.length` (Equation (2) of `arXiv:2105.07073`) without
   increasing weighted path length.

## Main definitions

* `IsMinTuple`: `n` trees extracted from a forest having minimum weight among all remaining trees.
* `IsNaryHuffmanBuild`: relational specification of greedy `n`-ary Huffman forest merges.

## Main results

* `IsNaryHuffmanBuild.weightedPathLength_le_join`: skeleton optimality of `IsNaryHuffmanBuild`.
* `IsNaryHuffmanBuild.weightedPathLength_le`: optimality over all full `n`-ary trees.
* `exists_minimal_placeholders_wpl_le`: placeholder-pruning reduction to minimal `N_pl`.
-/

public section

namespace Papers.arxiv_2105_07073

open Cslib.Algorithms.Lean.Huffman

/-! ## Relational specification of `n`-ary Huffman tree construction -/

/-- `ts : Fin n → NaryTree n α` is a minimum-weight `n`-tuple extracted from forest `F` leaving
`F_rest`. -/
structure IsMinTuple {n : ℕ} {α β : Type*} [AddCommMonoid β] [LE β] (w : α → β)
    (F : List (NaryTree n α)) (ts : Fin n → NaryTree n α) (F_rest : List (NaryTree n α)) :
    Prop where
  /-- Extracting `ts` from `F` leaves `F_rest` up to permutation. -/
  perm : F.Perm (List.ofFn ts ++ F_rest)
  /-- Every tree in `ts` has weight at most every remaining tree in `F_rest`. -/
  weight_le : ∀ (i : Fin n), ∀ t ∈ F_rest, (ts i).weight w ≤ t.weight w

/-- `IsNaryHuffmanBuild w F T` holds when `T` is obtained from forest `F` by repeatedly merging
`n` minimum-weight trees into a parent node (Section 2.1 of `arXiv:2105.07073`). -/
inductive IsNaryHuffmanBuild {n : ℕ} {α β : Type*} [AddCommMonoid β] [LE β] (w : α → β) :
    List (NaryTree n α) → NaryTree n α → Prop
  | single (t : NaryTree n α) : IsNaryHuffmanBuild w [t] t
  | step {F F_rest : List (NaryTree n α)} {ts : Fin n → NaryTree n α} {T : NaryTree n α} :
      IsMinTuple w F ts F_rest →
      IsNaryHuffmanBuild w (.node ts :: F_rest) T →
      IsNaryHuffmanBuild w F T

private theorem flatten_map_leaves_ofFn {n : ℕ} {α : Type*} (ts : Fin n → NaryTree n α) :
    ((List.ofFn ts).map NaryTree.leaves).flatten = (NaryTree.node ts).leaves := by
  rw [NaryTree.leaves_node, List.ofFn_eq_map, List.map_map, ← List.flatMap_def]
  rfl

theorem IsNaryHuffmanBuild.leaves_perm_flatten {n : ℕ} {α β : Type*} [AddCommMonoid β] [LE β]
    {w : α → β} {F : List (NaryTree n α)} {T : NaryTree n α} (h : IsNaryHuffmanBuild w F T) :
    T.leaves.Perm (F.map NaryTree.leaves).flatten := by
  induction h with
  | single t => simp
  | @step F F_rest ts T hmin _ ih =>
    have hstep : ((NaryTree.node ts :: F_rest).map NaryTree.leaves).flatten =
        ((List.ofFn ts ++ F_rest).map NaryTree.leaves).flatten := by
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append,
        flatten_map_leaves_ofFn]
    exact (hstep ▸ ih).trans (hmin.perm.symm.map NaryTree.leaves).flatten

theorem IsNaryHuffmanBuild.leaves_perm {n : ℕ} {α β : Type*} [AddCommMonoid β] [LE β]
    {w : α → β} {init : List α} {T : NaryTree n α}
    (h : IsNaryHuffmanBuild w (init.map .leaf) T) :
    T.leaves.Perm init := by
  simpa only [List.map_map, Function.comp_def, NaryTree.leaves_leaf, ← List.flatMap_def,
    List.flatMap_singleton'] using h.leaves_perm_flatten

/-! ## Depth-weighted `k`-slot greedy rearrangement -/

private def zipCost {γ β : Type*} [AddCommMonoid β] (W : γ → β)
    (xs : List γ) (ds : List ℕ) : β :=
  ((xs.zip ds).map fun p ↦ p.2 • W p.1).sum

private theorem zipCost_cons {γ β : Type*} [AddCommMonoid β] (W : γ → β)
    (x : γ) (xs : List γ) (d : ℕ) (ds : List ℕ) :
    zipCost W (x :: xs) (d :: ds) = d • W x + zipCost W xs ds := by
  simp [zipCost]

private theorem zipCost_append {γ β : Type*} [AddCommMonoid β] (W : γ → β)
    {xs₁ xs₂ : List γ} {ds₁ ds₂ : List ℕ} (hlen : xs₁.length = ds₁.length) :
    zipCost W (xs₁ ++ xs₂) (ds₁ ++ ds₂) = zipCost W xs₁ ds₁ + zipCost W xs₂ ds₂ := by
  induction xs₁ generalizing ds₁ with
  | nil =>
    cases ds₁ with
    | nil => simp [zipCost]
    | cons _ _ => simp at hlen
  | cons x xs₁ ih =>
    cases ds₁ with
    | nil => simp at hlen
    | cons d ds₁ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, zipCost_cons, ih hlen]
      ac_rfl

private theorem zipCost_replicate_eq_of_perm {γ β : Type*} [AddCommMonoid β] (W : γ → β)
    {u₁ u₂ : List γ} (hperm : u₁.Perm u₂) (D : ℕ) :
    zipCost W u₁ (List.replicate u₁.length D) = zipCost W u₂ (List.replicate u₂.length D) := by
  have hrep : ∀ l : List γ,
      zipCost W l (List.replicate l.length D) = (l.map fun x ↦ D • W x).sum := by
    intro l
    induction l with
    | nil => simp [zipCost]
    | cons x xs ih => simp [List.length_cons, List.replicate_succ, zipCost_cons, ih]
  rw [hrep, hrep]
  exact (hperm.map fun x ↦ D • W x).sum_eq

private theorem split_at_length {α₁ α₂ : Type*} (p : List α₁) (z : α₁) (q : List α₁)
    {es : List α₂} (hlen : (p ++ z :: q).length = es.length) :
    ∃ d_p d_z d_q, es = d_p ++ d_z :: d_q ∧ p.length = d_p.length ∧ q.length = d_q.length := by
  induction p generalizing es with
  | nil =>
    cases es with
    | nil => simp at hlen
    | cons d_z d_q => exact ⟨[], d_z, d_q, rfl, rfl, Nat.succ.inj hlen⟩
  | cons a p ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      rcases ih (Nat.succ.inj hlen) with ⟨d_p, d_z, d_q, rfl, hp, hq⟩
      exact ⟨e :: d_p, d_z, d_q, rfl, congrArg Nat.succ hp, hq⟩

private theorem zipCost_swap_head_tail {γ β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] (W : γ → β) {u z : γ} {p q : List γ} {D : ℕ} {es : List ℕ}
    (hlen : (p ++ z :: q).length = es.length)
    (hD : ∀ d ∈ es, d ≤ D) (hw : W z ≤ W u) :
    zipCost W (z :: (p ++ u :: q)) (D :: es) ≤
      zipCost W (u :: (p ++ z :: q)) (D :: es) := by
  rcases split_at_length p z q hlen with ⟨d_p, d_z, d_q, rfl, hp, _⟩
  simp only [zipCost_cons, zipCost_append W hp]
  have hle := add_le_add (rearrangement_nsmul_le (hD d_z (by simp)) hw)
    (le_refl (zipCost W p d_p + zipCost W q d_q))
  rwa [show D • W z + d_z • W u + (zipCost W p d_p + zipCost W q d_q) =
      D • W z + (zipCost W p d_p + (d_z • W u + zipCost W q d_q)) by ac_rfl,
    show d_z • W z + D • W u + (zipCost W p d_p + zipCost W q d_q) =
      D • W u + (zipCost W p d_p + (d_z • W z + zipCost W q d_q)) by ac_rfl] at hle

private theorem exists_mem_of_perm_append_lt {γ : Type*} {A B C D : List γ}
    (h : (A ++ B).Perm (C ++ D)) (hlt : A.length < C.length) :
    ∃ v ∈ C, v ∈ B := by
  induction A generalizing B C D with
  | nil =>
    cases C with
    | nil => simp at hlt
    | cons v C' =>
      exact ⟨v, List.mem_cons_self, by simpa using h.symm.subset List.mem_cons_self⟩
  | cons a A ih =>
    have ha : a ∈ C ++ D := h.subset List.mem_cons_self
    rcases List.mem_append.mp ha with haC | haD
    · rcases List.append_of_mem haC with ⟨C₁, C₂, rfl⟩
      have h' : (A ++ B).Perm ((C₁ ++ C₂) ++ D) := by
        have h1 : (a :: (A ++ B)).Perm (a :: ((C₁ ++ C₂) ++ D)) :=
          h.trans (by simp [List.append_assoc])
        exact List.Perm.cons_inv h1
      have hlt' : A.length < (C₁ ++ C₂).length := by
        simp only [List.length_cons, List.length_append] at hlt ⊢
        omega
      rcases ih h' hlt' with ⟨v, hvC, hvB⟩
      rcases List.mem_append.mp hvC with hv1 | hv2
      · exact ⟨v, List.mem_append_left _ hv1, hvB⟩
      · exact ⟨v, List.mem_append_right _ (List.mem_cons_of_mem _ hv2), hvB⟩
    · rcases List.append_of_mem haD with ⟨D₁, D₂, rfl⟩
      have h' : (A ++ B).Perm (C ++ (D₁ ++ D₂)) := by
        have hmid : ((C ++ D₁) ++ a :: D₂).Perm (a :: ((C ++ D₁) ++ D₂)) := List.perm_middle
        have h1 : (a :: (A ++ B)).Perm (a :: (C ++ (D₁ ++ D₂))) :=
          h.trans (by simpa [List.append_assoc] using hmid)
        exact List.Perm.cons_inv h1
      have hlt' : A.length < C.length := by
        simp only [List.length_cons] at hlt
        omega
      exact ih h' hlt'

/-- Generalized `k`-slot greedy rearrangement: moving a list `xs` of `k` minimum-weight items into
`k` maximum-depth slots `(D, ..., D)` never increases `zipCost`. -/
private theorem exists_perm_tail_zipCost_le_nary {γ β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] (W : γ → β) :
    ∀ {k : ℕ} {xs F_rest us tail : List γ} {D : ℕ} {es : List ℕ},
      xs.length = k →
      us.length = k →
      (xs ++ F_rest).Perm (us ++ tail) →
      (∀ x ∈ xs, ∀ z ∈ F_rest, W x ≤ W z) →
      tail.length = es.length →
      (∀ d ∈ es, d ≤ D) →
      ∃ tail' : List γ, tail'.Perm F_rest ∧
        zipCost W (xs ++ tail') (List.replicate k D ++ es) ≤
          zipCost W (us ++ tail) (List.replicate k D ++ es)
  | 0, xs, F_rest, us, tail, D, es, hxs, hus, hperm, _, _, _ => by
    have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero hxs
    have hus0 : us = [] := List.eq_nil_of_length_eq_zero hus
    subst hxs0 hus0
    exact ⟨tail, hperm.symm, le_rfl⟩
  | k + 1, xs, F_rest, us, tail, D, es, hxs, hus, hperm, hmin, hlen, hD => by
    cases xs with
    | nil => simp at hxs
    | cons x xs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hxs
      have hmin' : ∀ y ∈ xs', ∀ z ∈ F_rest, W y ≤ W z :=
        fun y hy z hz ↦ hmin y (List.mem_cons_of_mem x hy) z hz
      have hx_mem : x ∈ us ++ tail := hperm.subset List.mem_cons_self
      rcases List.mem_append.mp hx_mem with hx_us | hx_tail
      · rcases List.append_of_mem hx_us with ⟨u₁, u₂, rfl⟩
        have hu_perm : (u₁ ++ x :: u₂).Perm (x :: (u₁ ++ u₂)) := List.perm_middle
        have hu_len : (u₁ ++ u₂).length = k := by
          simp only [List.length_append, List.length_cons] at hus ⊢
          omega
        have hcost_eq :
            zipCost W ((x :: (u₁ ++ u₂)) ++ tail) (List.replicate (k + 1) D ++ es) =
              zipCost W ((u₁ ++ x :: u₂) ++ tail) (List.replicate (k + 1) D ++ es) := by
          have h1 : (x :: (u₁ ++ u₂)).length = (List.replicate (k + 1) D).length := by
            simp [hu_len]
          have h2 : (u₁ ++ x :: u₂).length = (List.replicate (k + 1) D).length := by
            simp [hus]
          rw [zipCost_append W h1, zipCost_append W h2]
          have hrep := zipCost_replicate_eq_of_perm W hu_perm D
          have hl1 : (u₁ ++ x :: u₂).length = k + 1 := hus
          have hl2 : (x :: (u₁ ++ u₂)).length = k + 1 := by simp [hu_len]
          rw [hl1, hl2] at hrep
          rw [hrep]
        have hperm' : (xs' ++ F_rest).Perm ((u₁ ++ u₂) ++ tail) :=
          List.Perm.cons_inv (hperm.trans (hu_perm.append_right tail))
        rcases exists_perm_tail_zipCost_le_nary W hxs hu_len hperm' hmin' hlen hD with
          ⟨tail', htp, hle⟩
        refine ⟨tail', htp, ?_⟩
        rw [← hcost_eq]
        simp only [List.cons_append, List.replicate_succ, zipCost_cons]
        exact add_le_add le_rfl hle
      · rcases List.append_of_mem hx_tail with ⟨p, q, rfl⟩
        have hperm_no_x : (xs' ++ F_rest).Perm (us ++ (p ++ q)) := by
          have hmid : ((us ++ p) ++ x :: q).Perm (x :: ((us ++ p) ++ q)) := List.perm_middle
          have h1 : (x :: (xs' ++ F_rest)).Perm (x :: (us ++ (p ++ q))) :=
            hperm.trans (by simpa [List.append_assoc] using hmid)
          exact List.Perm.cons_inv h1
        have hlt_len : xs'.length < us.length := by omega
        rcases exists_mem_of_perm_append_lt hperm_no_x hlt_len with ⟨v, hv_us, hv_F⟩
        rcases List.append_of_mem hv_us with ⟨u₁, u₂, rfl⟩
        have hu_perm : (u₁ ++ v :: u₂).Perm (v :: (u₁ ++ u₂)) := List.perm_middle
        have hu_len : (u₁ ++ u₂).length = k := by
          simp only [List.length_append, List.length_cons] at hus ⊢
          omega
        have hcost_reord :
            zipCost W ((v :: (u₁ ++ u₂)) ++ (p ++ x :: q)) (List.replicate (k + 1) D ++ es) =
              zipCost W ((u₁ ++ v :: u₂) ++ (p ++ x :: q)) (List.replicate (k + 1) D ++ es) := by
          have h1 : (v :: (u₁ ++ u₂)).length = (List.replicate (k + 1) D).length := by
            simp [hu_len]
          have h2 : (u₁ ++ v :: u₂).length = (List.replicate (k + 1) D).length := by
            simp [hus]
          rw [zipCost_append W h1, zipCost_append W h2]
          have hrep := zipCost_replicate_eq_of_perm W hu_perm D
          have hl1 : (u₁ ++ v :: u₂).length = k + 1 := hus
          have hl2 : (v :: (u₁ ++ u₂)).length = k + 1 := by simp [hu_len]
          rw [hl1, hl2] at hrep
          rw [hrep]
        have hswap :
            zipCost W (x :: ((u₁ ++ u₂) ++ (p ++ v :: q)))
                (D :: (List.replicate k D ++ es)) ≤
              zipCost W (v :: ((u₁ ++ u₂) ++ (p ++ x :: q)))
                (D :: (List.replicate k D ++ es)) := by
          have hlen_aug : (((u₁ ++ u₂) ++ p) ++ x :: q).length =
              (List.replicate k D ++ es).length := by
            simp only [List.length_append, List.length_cons, List.length_replicate] at hlen hu_len ⊢
            omega
          have hD_aug : ∀ d ∈ List.replicate k D ++ es, d ≤ D := by
            intro d hd
            rcases List.mem_append.mp hd with hd1 | hd2
            · exact (List.eq_of_mem_replicate hd1).le
            · exact hD d hd2
          simpa [List.append_assoc] using
            zipCost_swap_head_tail W hlen_aug hD_aug (hmin x List.mem_cons_self v hv_F)
        have hperm_next : (xs' ++ F_rest).Perm ((u₁ ++ u₂) ++ (p ++ v :: q)) := by
          have h2 : ((u₁ ++ v :: u₂) ++ (p ++ q)).Perm ((u₁ ++ u₂) ++ (p ++ v :: q)) := by
            have ha : (u₁ ++ v :: u₂).Perm (v :: (u₁ ++ u₂)) := List.perm_middle
            have hb : (v :: (((u₁ ++ u₂) ++ p) ++ q)).Perm (((u₁ ++ u₂) ++ p) ++ v :: q) :=
              List.perm_middle.symm
            exact (ha.append_right (p ++ q)).trans (by simpa [List.append_assoc] using hb)
          exact hperm_no_x.trans h2
        have hlen_pvq : (p ++ v :: q).length = es.length := by
          simp only [List.length_append, List.length_cons] at hlen ⊢
          exact hlen
        rcases exists_perm_tail_zipCost_le_nary W hxs hu_len hperm_next hmin' hlen_pvq hD with
          ⟨tail', htp, hle⟩
        refine ⟨tail', htp, ?_⟩
        calc zipCost W ((x :: xs') ++ tail') (List.replicate (k + 1) D ++ es)
            = D • W x + zipCost W (xs' ++ tail') (List.replicate k D ++ es) := by
              simp only [List.cons_append, List.replicate_succ, zipCost_cons]
          _ ≤ D • W x + zipCost W ((u₁ ++ u₂) ++ (p ++ v :: q)) (List.replicate k D ++ es) :=
              add_le_add le_rfl hle
          _ = zipCost W (x :: ((u₁ ++ u₂) ++ (p ++ v :: q))) (D :: (List.replicate k D ++ es)) := by
              simp only [zipCost_cons]
          _ ≤ zipCost W (v :: ((u₁ ++ u₂) ++ (p ++ x :: q))) (D :: (List.replicate k D ++ es)) :=
              hswap
          _ = zipCost W ((u₁ ++ v :: u₂) ++ (p ++ x :: q)) (List.replicate (k + 1) D ++ es) := by
              simpa [List.cons_append, List.replicate_succ] using hcost_reord

/-! ## Maximum-depth leftward rotation, `n`-ary relabeling, and cherry contraction -/

private def argmaxFin {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℕ) : Fin n :=
  (List.finRange n).foldl (fun best i ↦ if f best ≤ f i then i else best) ⟨0, hn⟩

private theorem le_argmaxFin {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℕ) (i : Fin n) :
    f i ≤ f (argmaxFin hn f) := by
  have hfold : ∀ (l : List (Fin n)) (init : Fin n),
      f init ≤ f (l.foldl (fun best j ↦ if f best ≤ f j then j else best) init) ∧
      ∀ j ∈ l, f j ≤ f (l.foldl (fun best k ↦ if f best ≤ f k then k else best) init) := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h ↦ nomatch h⟩
    | cons a l ih =>
      intro init
      dsimp only [List.foldl_cons]
      split_ifs with hle
      · rcases ih a with ⟨ha, hl⟩
        exact ⟨hle.trans ha, fun j hj ↦ (List.mem_cons.mp hj).elim (fun h ↦ h ▸ ha) (hl j)⟩
      · rcases ih init with ⟨hi, hl⟩
        exact ⟨hi, fun j hj ↦ (List.mem_cons.mp hj).elim (fun h ↦ h ▸ (by omega)) (hl j)⟩
  exact (hfold (List.finRange n) ⟨0, hn⟩).2 i (List.mem_finRange i)

private theorem sup_eq_argmaxFin {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℕ) :
    Finset.univ.sup f = f (argmaxFin hn f) := by
  refine le_antisymm ?_ (Finset.le_sup (Finset.mem_univ _))
  exact Finset.sup_le fun i _ ↦ le_argmaxFin hn f i

private def rotateDeepestLeft {n : ℕ} {δ : Type*} (hn : 1 ≤ n) : NaryTree n δ → NaryTree n δ
  | .leaf a => .leaf a
  | .node ch =>
    let i₀ := argmaxFin hn fun i ↦ (ch i).maxDepth
    let rot₀ := rotateDeepestLeft hn (ch i₀)
    .node fun i ↦ if i.val = 0 then rot₀ else ch (Equiv.swap ⟨0, hn⟩ i₀ i)

private theorem maxDepth_rotateDeepestLeft {n : ℕ} {δ : Type*} (hn : 1 ≤ n) (T : NaryTree n δ) :
    (rotateDeepestLeft hn T).maxDepth = T.maxDepth := by
  induction T with
  | leaf _ => rfl
  | node ch ih =>
    simp only [rotateDeepestLeft, NaryTree.maxDepth_node]
    congr 1
    let i₀ := argmaxFin hn fun i ↦ (ch i).maxDepth
    let e := Equiv.swap (⟨0, hn⟩ : Fin n) i₀
    have hsup_eq : ∀ i : Fin n,
        (if i.val = 0 then rotateDeepestLeft hn (ch i₀) else ch (e i)).maxDepth =
          (ch (e i)).maxDepth := by
      intro i
      split_ifs with h0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext h0
        subst hi0
        simpa [e] using ih i₀
      · rfl
    rw [Finset.sup_congr rfl fun i _ ↦ hsup_eq i]
    refine le_antisymm
      (Finset.sup_le fun i _ ↦ Finset.le_sup (f := fun j ↦ (ch j).maxDepth) (Finset.mem_univ (e i)))
      (Finset.sup_le fun i _ ↦ ?_)
    simpa [e.apply_symm_apply] using
      Finset.le_sup (f := fun j ↦ (ch (e j)).maxDepth) (Finset.mem_univ (e.symm i))

private theorem leaves_rotateDeepestLeft_perm {n : ℕ} {δ : Type*} (hn : 1 ≤ n)
    (T : NaryTree n δ) : (rotateDeepestLeft hn T).leaves.Perm T.leaves := by
  induction T with
  | leaf _ => exact List.Perm.refl _
  | node ch ih =>
    let i₀ := argmaxFin hn fun i ↦ (ch i).maxDepth
    let e := Equiv.swap (⟨0, hn⟩ : Fin n) i₀
    have h1 : (rotateDeepestLeft hn (.node ch)).leaves.Perm (NaryTree.node (ch ∘ e)).leaves := by
      simp only [rotateDeepestLeft, NaryTree.leaves_node]
      refine List.Perm.flatMap (List.Perm.refl _) fun i _ ↦ ?_
      dsimp only [Function.comp_apply]
      split_ifs with h0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext h0
        subst hi0
        simpa [e] using ih i₀
      · exact List.Perm.refl _
    exact h1.trans (NaryTree.leaves_node_comp_perm ch e)

private theorem weightedPathLength_rotateDeepestLeft {n : ℕ} {δ β : Type*} [AddCommMonoid β]
    (hn : 1 ≤ n) (W : δ → β) (T : NaryTree n δ) :
    (rotateDeepestLeft hn T).weightedPathLength W = T.weightedPathLength W := by
  induction T with
  | leaf _ => rfl
  | node ch ih =>
    let i₀ := argmaxFin hn fun i ↦ (ch i).maxDepth
    let e := Equiv.swap (⟨0, hn⟩ : Fin n) i₀
    have h1 : (rotateDeepestLeft hn (.node ch)).weightedPathLength W =
        (NaryTree.node (ch ∘ e)).weightedPathLength W := by
      simp only [rotateDeepestLeft, NaryTree.weightedPathLength_node, Function.comp_apply]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with h0
        · have hi0 : i = ⟨0, hn⟩ := Fin.ext h0
          subst hi0
          simpa [e] using ih i₀
        · rfl
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with h0
        · have hi0 : i = ⟨0, hn⟩ := Fin.ext h0
          subst hi0
          simpa [e] using
            NaryTree.weight_eq_of_leaves_perm W (leaves_rotateDeepestLeft_perm hn (ch i₀))
        · rfl
    exact h1.trans (NaryTree.weightedPathLength_node_comp W ch e)

private inductive LeftNaryCherryAtDepth {n : ℕ} {δ : Type*} (hn : 1 ≤ n) :
    NaryTree n δ → ℕ → (Fin n → δ) → (δ → NaryTree n δ) → Prop
  | base (u : Fin n → δ) :
      LeftNaryCherryAtDepth hn (.node fun i ↦ .leaf (u i)) 1 u .leaf
  | left {ch : Fin n → NaryTree n δ} {d : ℕ} {u : Fin n → δ} {C : δ → NaryTree n δ} :
      LeftNaryCherryAtDepth hn (ch ⟨0, hn⟩) d u C →
      LeftNaryCherryAtDepth hn (.node ch) (d + 1) u
        (fun z ↦ .node fun i ↦ if i.val = 0 then C z else ch i)

private theorem exists_leftNaryCherryAtDepth_rotateDeepestLeft {n : ℕ} {δ : Type*} (hn : 1 ≤ n)
    (ch : Fin n → NaryTree n δ) :
    ∃ u C, LeftNaryCherryAtDepth hn (rotateDeepestLeft hn (.node ch))
      (NaryTree.node ch).maxDepth u C := by
  suffices h : ∀ T : NaryTree n δ, 1 ≤ T.maxDepth →
      ∃ u C, LeftNaryCherryAtDepth hn (rotateDeepestLeft hn T) T.maxDepth u C from
    h (.node ch) (by simp)
  intro T
  induction T with
  | leaf _ => intro h1; simp at h1
  | node ch ih =>
    intro _
    let i₀ := argmaxFin hn fun i ↦ (ch i).maxDepth
    let e := Equiv.swap (⟨0, hn⟩ : Fin n) i₀
    have hsup : (NaryTree.node ch).maxDepth = (ch i₀).maxDepth + 1 := by
      rw [NaryTree.maxDepth_node, sup_eq_argmaxFin hn]
    have hmax_le : ∀ i : Fin n, (ch (e i)).maxDepth ≤ (ch i₀).maxDepth := fun i ↦
      le_argmaxFin hn (fun j ↦ (ch j).maxDepth) (e i)
    by_cases h0 : (ch i₀).maxDepth = 0
    · have hleaf : ∀ i : Fin n, ∃ a, ch (e i) = .leaf a := by
        intro i
        cases hc : ch (e i) with
        | leaf a => exact ⟨a, rfl⟩
        | node sub =>
          have := hmax_le i
          rw [hc, NaryTree.maxDepth_node, h0] at this
          omega
      choose u hu using hleaf
      have hrot : rotateDeepestLeft hn (.node ch) = .node fun i ↦ .leaf (u i) := by
        simp only [rotateDeepestLeft]
        refine congrArg NaryTree.node (funext fun i ↦ ?_)
        split_ifs with hi0
        · have hi : i = ⟨0, hn⟩ := Fin.ext hi0
          subst hi
          have he0 : ch i₀ = .leaf (u ⟨0, hn⟩) := by simpa [e] using hu ⟨0, hn⟩
          rw [he0]
          rfl
        · exact hu i
      rw [hrot, hsup, h0]
      exact ⟨u, .leaf, .base u⟩
    · have hpos : 1 ≤ (ch i₀).maxDepth := by omega
      rcases ih i₀ hpos with ⟨u, C, hC⟩
      let f : Fin n → NaryTree n δ :=
        fun i ↦ if i.val = 0 then rotateDeepestLeft hn (ch i₀) else ch (e i)
      have hrot_eq : rotateDeepestLeft hn (.node ch) = .node f := rfl
      have hC' : LeftNaryCherryAtDepth hn (f ⟨0, hn⟩) (ch i₀).maxDepth u C := by
        simpa [f] using hC
      rw [hrot_eq, hsup]
      exact ⟨u, fun z ↦ .node fun i ↦ if i.val = 0 then C z else f i,
        LeftNaryCherryAtDepth.left hC'⟩

private theorem finRange_cons_zero {n : ℕ} (hn : 1 ≤ n) :
    ∃ rest : List (Fin n), List.finRange n = ⟨0, hn⟩ :: rest ∧
      ∀ i ∈ rest, i.val ≠ 0 := by
  cases h : List.finRange n with
  | nil =>
    have := congrArg List.length h
    simp at this
    omega
  | cons x rest =>
    have hlen0 : 0 < (List.finRange n).length := by rw [List.length_finRange]; omega
    have hx0 : x = ⟨0, hn⟩ := by
      have h0 : (List.finRange n)[0]'hlen0 = ⟨0, hn⟩ := List.getElem_finRange (by omega)
      have h1 : (List.finRange n)[0]'hlen0 = x := by simp [h]
      rw [h1] at h0
      exact h0
    subst hx0
    refine ⟨rest, rfl, fun i hi hv ↦ ?_⟩
    have hnodup := List.nodup_finRange n
    rw [h, List.nodup_cons] at hnodup
    have hi0 : i = ⟨0, hn⟩ := Fin.ext hv
    exact hnodup.1 (hi0 ▸ hi)

private theorem LeftNaryCherryAtDepth.leaves_and_depths {n : ℕ} {δ : Type*} {hn : 1 ≤ n}
    {T : NaryTree n δ} {D : ℕ} {u : Fin n → δ} {C : δ → NaryTree n δ}
    (h : LeftNaryCherryAtDepth hn T D u C) :
    ∃ tail ds,
      T.leaves = List.ofFn u ++ tail ∧
      (∀ z, (C z).leaves = z :: tail) ∧
      T.leafDepths.map Prod.snd = List.replicate n D ++ ds ∧
      tail.length = ds.length := by
  induction h with
  | base u =>
    refine ⟨[], [], ?_, fun _ ↦ rfl, ?_, rfl⟩
    · rw [List.append_nil, NaryTree.leaves_node, List.ofFn_eq_map]
      simp only [NaryTree.leaves_leaf]
      induction List.finRange n with
      | nil => rfl
      | cons x xs ih => simp [ih]
    · rw [NaryTree.leafDepths_node, List.map_flatMap]
      have hconst : ((List.finRange n).flatMap fun i ↦
          ((NaryTree.leaf (n := n) (u i)).leafDepths.map fun p ↦ (p.1, p.2 + 1)).map Prod.snd) =
          (List.finRange n).map fun _ ↦ 1 := by
        simp only [NaryTree.leafDepths_leaf, List.map_cons, List.map_nil]
        induction List.finRange n with
        | nil => rfl
        | cons x xs ih => simp [ih]
      rw [hconst, List.map_const', List.length_finRange, List.append_nil]
  | @left ch d u C hl ih =>
    rcases ih with ⟨tail_0, ds_0, h0_leaves, hC_leaves, h0_depths, hlen_0⟩
    rcases finRange_cons_zero hn with ⟨rest, hfr, hrest_ne⟩
    let tail_rest := rest.flatMap fun i ↦ (ch i).leaves
    let ds_rest := rest.flatMap fun i ↦ ((ch i).leafDepths.map Prod.snd).map (· + 1)
    refine ⟨tail_0 ++ tail_rest, ds_0.map (· + 1) ++ ds_rest, ?_, ?_, ?_, ?_⟩
    · rw [NaryTree.leaves_node, hfr, List.flatMap_cons, h0_leaves, List.append_assoc]
    · intro z
      rw [NaryTree.leaves_node, hfr, List.flatMap_cons]
      have h0z : (if (⟨0, hn⟩ : Fin n).val = 0 then C z else ch ⟨0, hn⟩).leaves = z :: tail_0 := by
        simpa using hC_leaves z
      have hrz : (rest.flatMap fun i ↦ (if i.val = 0 then C z else ch i).leaves) = tail_rest := by
        refine List.flatMap_congr fun i hi ↦ ?_
        simp [hrest_ne i hi]
      rw [h0z, hrz, List.cons_append]
    · rw [NaryTree.leafDepths_node, hfr, List.flatMap_cons, List.map_append]
      have h0d : (((ch ⟨0, hn⟩).leafDepths.map fun p ↦ (p.1, p.2 + 1)).map Prod.snd) =
          List.replicate n (d + 1) ++ ds_0.map (· + 1) := by
        have hm : (((ch ⟨0, hn⟩).leafDepths.map fun p ↦ (p.1, p.2 + 1)).map Prod.snd) =
            ((ch ⟨0, hn⟩).leafDepths.map Prod.snd).map (· + 1) := by
          simp [List.map_map, Function.comp_def]
        rw [hm, h0_depths, List.map_append, List.map_replicate]
      have hrd : ((rest.flatMap fun i ↦
          (ch i).leafDepths.map fun p ↦ (p.1, p.2 + 1)).map Prod.snd) = ds_rest := by
        rw [List.map_flatMap]
        refine List.flatMap_congr fun i _ ↦ ?_
        simp [List.map_map, Function.comp_def]
      rw [h0d, hrd, List.append_assoc]
    · simp only [tail_rest, ds_rest, List.length_append, List.length_flatMap, List.length_map,
        hlen_0]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
      rw [← NaryTree.map_fst_leafDepths (ch i), List.length_map]

private def slicePrefix {n : ℕ} (len : Fin n → ℕ) (i : Fin n) : ℕ :=
  ((List.finRange n).take i.val |>.map len).sum

private def relabel {n : ℕ} {δ γ : Type*} (fb : γ) : NaryTree n δ → List γ → NaryTree n γ
  | .leaf _, xs => .leaf (xs.headD fb)
  | .node ch, xs =>
    .node fun i ↦
      let start := slicePrefix (fun j ↦ (ch j).leaves.length) i
      let len := (ch i).leaves.length
      relabel fb (ch i) ((xs.drop start).take len)

private theorem take_add_one_finRange {n k : ℕ} (hk : k < n) :
    (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
  have hlt : k < (List.finRange n).length := by rw [List.length_finRange]; exact hk
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, List.getElem_finRange hlt]
  simp

private theorem flatMap_slice_eq {n : ℕ} {γ : Type*} (len : Fin n → ℕ) (xs : List γ)
    (hlen : xs.length = ((List.finRange n).map len).sum) :
    ((List.finRange n).flatMap fun i ↦ (xs.drop (slicePrefix len i)).take (len i)) = xs := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ n),
      (((List.finRange n).take k).flatMap fun i ↦
        (xs.drop (slicePrefix len i)).take (len i)) =
        xs.take (((List.finRange n).take k).map len).sum := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [take_add_one_finRange hk, List.flatMap_append, List.flatMap_singleton, ih (by omega),
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      set s := (((List.finRange n).take k).map len).sum
      have hs_eq : slicePrefix len ⟨k, hk⟩ = s := rfl
      rw [hs_eq]
      exact (List.take_add (i := s) (j := len ⟨k, hk⟩) (l := xs)).symm
  have hfull := hgen n le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  rw [hfull, ← hlen, List.take_length]

private theorem zip_flatMap_eq {α₁ α₂ γ : Type*} (l : List γ) (f : γ → List α₁)
    (g : γ → List α₂) (h : ∀ x ∈ l, (f x).length = (g x).length) :
    (l.flatMap f).zip (l.flatMap g) = l.flatMap fun x ↦ (f x).zip (g x) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [List.zip_append (h x List.mem_cons_self),
      ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

private theorem relabel_spec {n : ℕ} {δ γ : Type*} (fb : γ) (T : NaryTree n δ)
    {xs : List γ} (hlen : xs.length = T.leaves.length) :
    (relabel fb T xs).leaves = xs ∧
      (relabel fb T xs).leafDepths = xs.zip (T.leafDepths.map Prod.snd) := by
  induction T generalizing xs with
  | leaf _ =>
    cases xs with
    | nil => simp at hlen
    | cons x rest =>
      cases rest with
      | nil => simp [relabel]
      | cons _ _ => simp at hlen
  | node ch ih =>
    have hsum_len : xs.length = ((List.finRange n).map fun i ↦ (ch i).leaves.length).sum := by
      simpa [NaryTree.leaves_node, List.length_flatMap] using hlen
    have hslice_len : ∀ i : Fin n,
        ((xs.drop (slicePrefix (fun j ↦ (ch j).leaves.length) i)).take
          (ch i).leaves.length).length = (ch i).leaves.length := by
      intro i
      rw [List.length_take, List.length_drop]
      have hpart : slicePrefix (fun j ↦ (ch j).leaves.length) i + (ch i).leaves.length ≤
          ((List.finRange n).map fun j ↦ (ch j).leaves.length).sum := by
        have hsub : ((List.finRange n).take (i.val + 1) ++
            (List.finRange n).drop (i.val + 1)) = List.finRange n :=
          List.take_append_drop _ _
        have hsum_split :
            (((List.finRange n).take i.val).map fun j ↦ (ch j).leaves.length).sum +
              (ch i).leaves.length +
              (((List.finRange n).drop (i.val + 1)).map fun j ↦ (ch j).leaves.length).sum =
            ((List.finRange n).map fun j ↦ (ch j).leaves.length).sum := by
          conv_rhs => rw [← hsub, take_add_one_finRange i.isLt]
          simp [List.map_append, List.sum_append, add_assoc]
        unfold slicePrefix
        omega
      omega
    have hflat := flatMap_slice_eq (fun j ↦ (ch j).leaves.length) xs hsum_len
    constructor
    · simp only [relabel, NaryTree.leaves_node]
      have hcongr : ((List.finRange n).flatMap fun i ↦
          (relabel fb (ch i) ((xs.drop (slicePrefix (fun j ↦ (ch j).leaves.length) i)).take
            (ch i).leaves.length)).leaves) =
          (List.finRange n).flatMap fun i ↦
            (xs.drop (slicePrefix (fun j ↦ (ch j).leaves.length) i)).take (ch i).leaves.length :=
        List.flatMap_congr fun i _ ↦ (ih i (hslice_len i)).1
      rw [hcongr, hflat]
    · simp only [relabel, NaryTree.leafDepths_node, List.map_flatMap]
      have hcongr : ((List.finRange n).flatMap fun i ↦
          (relabel fb (ch i) ((xs.drop (slicePrefix (fun j ↦ (ch j).leaves.length) i)).take
            (ch i).leaves.length)).leafDepths.map fun p ↦ (p.1, p.2 + 1)) =
          (List.finRange n).flatMap fun i ↦
            ((xs.drop (slicePrefix (fun j ↦ (ch j).leaves.length) i)).take
              (ch i).leaves.length).zip
              (((ch i).leafDepths.map fun p ↦ (p.1, p.2 + 1)).map Prod.snd) := by
        refine List.flatMap_congr fun i _ ↦ ?_
        rw [(ih i (hslice_len i)).2]
        simp [List.zip_map_right, List.map_map, Function.comp_def]
      rw [hcongr, ← zip_flatMap_eq, hflat]
      intro i _
      rw [hslice_len i, List.length_map, List.length_map, ← NaryTree.map_fst_leafDepths (ch i),
        List.length_map]

private theorem LeftNaryCherryAtDepth.relabel_spec {n : ℕ} {δ γ : Type*} {hn : 1 ≤ n}
    {T : NaryTree n δ} {D : ℕ} {u : Fin n → δ} {C : δ → NaryTree n δ}
    (h : LeftNaryCherryAtDepth hn T D u C) (fb : γ) (v : Fin n → γ) {rest : List γ}
    (hlen : (List.ofFn v ++ rest).length = T.leaves.length) :
    ∃ C' : γ → NaryTree n γ,
      LeftNaryCherryAtDepth hn (relabel fb T (List.ofFn v ++ rest)) D v C' ∧
      ∀ z, (C' z).leaves = z :: rest := by
  induction h generalizing rest with
  | base u =>
    have hlen_u : (NaryTree.node fun i ↦ NaryTree.leaf (u i)).leaves.length = n := by
      simp
    have hrest_nil : rest = [] := by
      simp only [List.length_append, List.length_ofFn, hlen_u] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest_nil
    have hrelabel : relabel fb (.node fun i ↦ .leaf (u i)) (List.ofFn v ++ []) =
        .node fun i ↦ .leaf (v i) := by
      simp only [relabel, List.append_nil]
      refine congrArg NaryTree.node (funext fun i ↦ ?_)
      have hstart :
          slicePrefix (fun j ↦ (NaryTree.leaf (n := n) (u j)).leaves.length) i = i.val := by
        unfold slicePrefix
        simp [NaryTree.leaves_leaf]
      rw [hstart]
      simp only [NaryTree.leaves_leaf, List.length_singleton]
      have htake : ((List.ofFn v).drop i.val).take 1 = [v i] := by
        have hdrop : (List.ofFn v).drop i.val = v i :: (List.ofFn v).drop (i.val + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp)]
          simp
        rw [hdrop]
        rfl
      rw [htake]
      rfl
    rw [hrelabel]
    exact ⟨.leaf, .base v, fun _ ↦ rfl⟩
  | @left ch d u C hl ih =>
    rcases hl.leaves_and_depths with ⟨tail_0, _, h0_leaves, _, _, _⟩
    rcases finRange_cons_zero hn with ⟨frest, hfr, hfrest_ne⟩
    have hleaves_node : (NaryTree.node ch).leaves = (ch ⟨0, hn⟩).leaves ++
        frest.flatMap fun i ↦ (ch i).leaves := by
      rw [NaryTree.leaves_node, hfr, List.flatMap_cons]
    have h0_len : (ch ⟨0, hn⟩).leaves.length = n + tail_0.length := by
      rw [h0_leaves, List.length_append, List.length_ofFn]
    have hrest_len_ge : tail_0.length ≤ rest.length := by
      rw [hleaves_node, List.length_append, List.length_append, List.length_ofFn, h0_len] at hlen
      omega
    let rest₁ := rest.take tail_0.length
    let rest₂ := rest.drop tail_0.length
    have hrest_split : rest = rest₁ ++ rest₂ := (List.take_append_drop _ _).symm
    have hlen₁ : (List.ofFn v ++ rest₁).length = (ch ⟨0, hn⟩).leaves.length := by
      rw [List.length_append, List.length_ofFn, h0_len]
      simp only [rest₁, List.length_take]
      omega
    rcases ih hlen₁ with ⟨C'₀, hC'₀, hC'₀_leaves⟩
    let xs := List.ofFn v ++ rest
    have hxs_take : (xs.drop (slicePrefix (fun j ↦ (ch j).leaves.length) ⟨0, hn⟩)).take
        (ch ⟨0, hn⟩).leaves.length = List.ofFn v ++ rest₁ := by
      have h0s : slicePrefix (fun j ↦ (ch j).leaves.length) ⟨0, hn⟩ = 0 := by
        simp [slicePrefix]
      rw [h0s, List.drop_zero, show xs = (List.ofFn v ++ rest₁) ++ rest₂ by
        simp [xs, hrest_split, List.append_assoc]]
      exact List.take_left' hlen₁
    let f : Fin n → NaryTree n γ := fun i ↦
      relabel fb (ch i)
        ((xs.drop (slicePrefix (fun j ↦ (ch j).leaves.length) i)).take (ch i).leaves.length)
    have hf0 : f ⟨0, hn⟩ = relabel fb (ch ⟨0, hn⟩) (List.ofFn v ++ rest₁) := by
      simp only [f, hxs_take]
    have hC'_step : LeftNaryCherryAtDepth hn (.node f) (d + 1) v
        (fun z ↦ .node fun i ↦ if i.val = 0 then C'₀ z else f i) :=
      LeftNaryCherryAtDepth.left (hf0 ▸ hC'₀)
    refine ⟨fun z ↦ .node fun i ↦ if i.val = 0 then C'₀ z else f i, hC'_step, fun z ↦ ?_⟩
    have hnode_leaves : (NaryTree.node f).leaves = xs :=
      (Papers.arxiv_2105_07073.relabel_spec fb (.node ch) hlen).1
    have hf_split : (NaryTree.node f).leaves = (f ⟨0, hn⟩).leaves ++
        frest.flatMap fun i ↦ (f i).leaves := by
      rw [NaryTree.leaves_node, hfr, List.flatMap_cons]
    have hf0_leaves : (f ⟨0, hn⟩).leaves = List.ofFn v ++ rest₁ := by
      rw [hf0]
      exact (Papers.arxiv_2105_07073.relabel_spec fb (ch ⟨0, hn⟩) hlen₁).1
    have hfrest_leaves : (frest.flatMap fun i ↦ (f i).leaves) = rest₂ := by
      rw [hf0_leaves, hnode_leaves,
        show xs = (List.ofFn v ++ rest₁) ++ rest₂ by simp [xs, hrest_split, List.append_assoc]]
        at hf_split
      exact List.append_cancel_left hf_split.symm
    rw [NaryTree.leaves_node, hfr, List.flatMap_cons]
    have h0z : (if (⟨0, hn⟩ : Fin n).val = 0 then C'₀ z else f ⟨0, hn⟩).leaves = z :: rest₁ := by
      simpa using hC'₀_leaves z
    have hrz : (frest.flatMap fun i ↦ (if i.val = 0 then C'₀ z else f i).leaves) = rest₂ := by
      rw [← hfrest_leaves]
      refine List.flatMap_congr fun i hi ↦ ?_
      simp [hfrest_ne i hi]
    rw [h0z, hrz, List.cons_append, ← hrest_split]

private theorem exists_naryCherry_weightedPathLength_le {n : ℕ} {γ β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    (hn : 1 ≤ n) (W : γ → β) {ts : Fin n → γ} {F_rest : List γ} (ch : Fin n → NaryTree n γ)
    (hperm : (NaryTree.node ch).leaves.Perm (List.ofFn ts ++ F_rest))
    (hmin : ∀ i : Fin n, ∀ z ∈ F_rest, W (ts i) ≤ W z) :
    ∃ (S' : NaryTree n γ) (C' : γ → NaryTree n γ) (tail' : List γ),
      LeftNaryCherryAtDepth hn S' (NaryTree.node ch).maxDepth ts C' ∧
      S'.leaves = List.ofFn ts ++ tail' ∧
      tail'.Perm F_rest ∧
      (∀ z, (C' z).leaves = z :: tail') ∧
      S'.weightedPathLength W ≤ (NaryTree.node ch).weightedPathLength W := by
  let S₁ := rotateDeepestLeft hn (NaryTree.node ch)
  rcases exists_leftNaryCherryAtDepth_rotateDeepestLeft hn ch with ⟨u, C, hC⟩
  rcases hC.leaves_and_depths with ⟨tail, ds, hS₁_leaves, _, hS₁_depths, htail_len⟩
  have hperm₁ : (List.ofFn ts ++ F_rest).Perm (List.ofFn u ++ tail) :=
    hS₁_leaves ▸ hperm.symm.trans (leaves_rotateDeepestLeft_perm hn (NaryTree.node ch)).symm
  have hD_ds : ∀ d ∈ ds, d ≤ (NaryTree.node ch).maxDepth := by
    intro d hd
    have hmem_d : d ∈ S₁.leafDepths.map Prod.snd :=
      hS₁_depths ▸ List.mem_append_right _ hd
    rcases List.mem_map.mp hmem_d with ⟨p, hp, rfl⟩
    exact (NaryTree.snd_le_maxDepth_of_mem_leafDepths hp).trans_eq
      (maxDepth_rotateDeepestLeft hn _)
  have hmin_list : ∀ x ∈ List.ofFn ts, ∀ z ∈ F_rest, W x ≤ W z := by
    intro x hx z hz
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    exact hmin i z hz
  rcases exists_perm_tail_zipCost_le_nary W (List.length_ofFn (f := ts))
      (List.length_ofFn (f := u)) hperm₁ hmin_list htail_len hD_ds with
    ⟨tail', htail'_perm, hle⟩
  have hlen_relabel : (List.ofFn ts ++ tail').length = S₁.leaves.length :=
    hS₁_leaves ▸ ((List.Perm.append_left (List.ofFn ts) htail'_perm).trans hperm₁).length_eq
  let fb := ts ⟨0, hn⟩
  rcases relabel_spec fb S₁ hlen_relabel with ⟨hS'_leaves, hS'_depths⟩
  rcases hC.relabel_spec fb ts hlen_relabel with ⟨C', hC', hC'_leaves⟩
  let S' := relabel fb S₁ (List.ofFn ts ++ tail')
  refine ⟨S', C', tail', hC', hS'_leaves, htail'_perm, hC'_leaves, ?_⟩
  rw [← weightedPathLength_rotateDeepestLeft hn W (.node ch),
    NaryTree.weightedPathLength_eq_sum_leafDepths W S',
    NaryTree.weightedPathLength_eq_sum_leafDepths W S₁,
    ← List.zip_unzip S₁.leafDepths, List.unzip_fst, List.unzip_snd,
    NaryTree.map_fst_leafDepths, hS'_depths, hS₁_leaves, hS₁_depths]
  exact hle

private theorem LeftNaryCherryAtDepth.weight_contract_eq {n : ℕ} {γ β : Type*} [AddCommMonoid β]
    {hn : 1 ≤ n} {S : NaryTree n γ} {D : ℕ} {u : Fin n → γ} {C : γ → NaryTree n γ}
    (h : LeftNaryCherryAtDepth hn S D u C) (W : γ → β) {z : γ}
    (hz : W z = ∑ i : Fin n, W (u i)) :
    (C z).weight W = S.weight W := by
  induction h with
  | base _ => exact hz
  | @left ch d u C hl ih =>
    simp only [NaryTree.weight_node]
    have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
    have hhead : (if (⟨0, hn⟩ : Fin n).val = 0 then C z else ch ⟨0, hn⟩).weight W =
        (ch ⟨0, hn⟩).weight W := by
      simpa using ih hz
    have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hn⟩,
        (if i.val = 0 then C z else ch i).weight W =
        ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (ch i).weight W := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv)
      simp [hne]
    rw [hhead, hrest]

private theorem LeftNaryCherryAtDepth.weightedPathLength_eq_contract_add {n : ℕ} {γ β : Type*}
    [AddCommMonoid β] {hn : 1 ≤ n} {S : NaryTree n γ} {D : ℕ} {u : Fin n → γ}
    {C : γ → NaryTree n γ} (h : LeftNaryCherryAtDepth hn S D u C) (W : γ → β) {z : γ}
    (hz : W z = ∑ i : Fin n, W (u i)) :
    S.weightedPathLength W = (C z).weightedPathLength W + ∑ i : Fin n, W (u i) := by
  induction h with
  | base _ => simp
  | @left ch d u C hl ih =>
    simp only [NaryTree.weightedPathLength_node]
    have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hwt_eq : ∑ i : Fin n, (if i.val = 0 then C z else ch i).weight W =
        ∑ i : Fin n, (ch i).weight W := by
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
      have hhead : (if (⟨0, hn⟩ : Fin n).val = 0 then C z else ch ⟨0, hn⟩).weight W =
          (ch ⟨0, hn⟩).weight W := by
        simpa using hl.weight_contract_eq W hz
      have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hn⟩,
          (if i.val = 0 then C z else ch i).weight W =
          ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (ch i).weight W := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv)
        simp [hne]
      rw [hhead, hrest]
    rw [hwt_eq]
    rw [← Finset.add_sum_erase _ (fun i ↦ (ch i).weightedPathLength W) h0,
      ← Finset.add_sum_erase _
        (fun i ↦ (if i.val = 0 then C z else ch i).weightedPathLength W) h0]
    have hhead_wpl :
        (if (⟨0, hn⟩ : Fin n).val = 0 then C z else ch ⟨0, hn⟩).weightedPathLength W =
          (C z).weightedPathLength W := by simp
    have hrest_wpl : ∑ i ∈ Finset.univ.erase ⟨0, hn⟩,
        (if i.val = 0 then C z else ch i).weightedPathLength W =
        ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (ch i).weightedPathLength W := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv)
      simp [hne]
    rw [hhead_wpl, hrest_wpl, ih hz]
    ac_rfl

private theorem LeftNaryCherryAtDepth.join_contract_eq {n : ℕ} {α : Type*} {hn : 1 ≤ n}
    {S : NaryTree n (NaryTree n α)} {D : ℕ} {ts : Fin n → NaryTree n α}
    {C : NaryTree n α → NaryTree n (NaryTree n α)} (h : LeftNaryCherryAtDepth hn S D ts C) :
    (C (.node ts)).join = S.join := by
  induction h with
  | base _ => rfl
  | @left ch d ts C _ ih =>
    simp only [NaryTree.join_node]
    refine congrArg NaryTree.node (funext fun i ↦ ?_)
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
      subst hi0
      simpa using ih
    · simp [hi]

/-! ## Main optimality theorems for `IsNaryHuffmanBuild` -/

/-- **Skeleton Optimality of `IsNaryHuffmanBuild`** (`2 ≤ n`): for any forest `F` and any full
`n`-ary skeleton `S` with `S.leaves.Perm F`, an `n`-ary Huffman merge tree `T` built from `F`
satisfies `T.weightedPathLength w ≤ S.join.weightedPathLength w`. -/
theorem IsNaryHuffmanBuild.weightedPathLength_le_join {n : ℕ} {α β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] (hn : 2 ≤ n)
    {w : α → β} {F : List (NaryTree n α)} {T : NaryTree n α}
    (hbuild : IsNaryHuffmanBuild w F T)
    (S : NaryTree n (NaryTree n α)) (hS : S.leaves.Perm F) :
    T.weightedPathLength w ≤ S.join.weightedPathLength w := by
  induction hbuild generalizing S with
  | single t =>
    obtain rfl := NaryTree.eq_leaf_of_leaves_perm_singleton hn hS
    exact le_rfl
  | @step F F_rest ts T hmin _ ih =>
    have h1 : 1 ≤ n := by omega
    cases S with
    | leaf a =>
      have hlen := (hS.trans hmin.perm).length_eq
      simp only [NaryTree.leaves_leaf, List.length_singleton, List.length_append,
        List.length_ofFn] at hlen
      omega
    | node ch =>
      let W : NaryTree n α → β := fun t ↦ t.weight w
      rcases exists_naryCherry_weightedPathLength_le h1 W ch (hS.trans hmin.perm)
          hmin.weight_le with
        ⟨S', C', tail', hC', hS'_leaves, htail'_perm, hC'_leaves, hwpl_le⟩
      have hS'_perm_S : S'.leaves.Perm (NaryTree.node ch).leaves :=
        hS'_leaves ▸ (List.Perm.append_left (List.ofFn ts) htail'_perm).trans
          (hS.trans hmin.perm).symm
      have hjoin_le :
          S'.join.weightedPathLength w ≤ (NaryTree.node ch).join.weightedPathLength w := by
        rw [NaryTree.weightedPathLength_join, NaryTree.weightedPathLength_join,
          (hS'_perm_S.map fun t ↦ t.weightedPathLength w).sum_eq]
        exact add_le_add hwpl_le le_rfl
      have hSc_perm : (C' (.node ts)).leaves.Perm (.node ts :: F_rest) :=
        hC'_leaves _ ▸ htail'_perm.cons (.node ts)
      exact (hC'.join_contract_eq ▸ ih _ hSc_perm).trans hjoin_le

/-- **Optimality of `n`-ary Huffman Coding over Full `n`-ary Trees** (`2 ≤ n`): every tree `T`
produced by `IsNaryHuffmanBuild w (init.map .leaf) T` minimizes `weightedPathLength w` over all
full `n`-ary trees `T'` whose leaf multiset is a permutation of `init`. -/
theorem IsNaryHuffmanBuild.weightedPathLength_le {n : ℕ} {α β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] (hn : 2 ≤ n)
    {w : α → β} {init : List α} {T : NaryTree n α}
    (hbuild : IsNaryHuffmanBuild w (init.map .leaf) T)
    (T' : NaryTree n α) (hT' : T'.leaves.Perm init) :
    T.weightedPathLength w ≤ T'.weightedPathLength w := by
  simpa only [NaryTree.join_map_leaf] using
    hbuild.weightedPathLength_le_join hn (T'.map NaryTree.leaf)
      (NaryTree.leaves_map NaryTree.leaf T' ▸ hT'.map NaryTree.leaf)

/-! ## Placeholder-pruning reduction to minimal `N_pl` -/

private theorem list_option_perm_symbol_placeholder {α : Type*} (l : List (Option α)) :
    l.Perm ((l.filterMap id).map some ++ List.replicate (l.filter Option.isNone).length none) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | none =>
      simp only [List.filterMap_cons, id_eq, List.filter_cons_of_pos Option.isNone_none,
        List.length_cons, List.replicate_succ]
      exact (List.Perm.cons none ih).trans List.perm_middle.symm
    | some a =>
      simp only [List.filterMap_cons, id_eq, Option.isNone_some, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg, List.map_cons, List.cons_append]
      exact List.Perm.cons (some a) ih

private theorem replicate_append_cons {m D : ℕ} (hm : 1 ≤ m) (ds : List ℕ) :
    List.replicate m D ++ ds = List.replicate (m - 1) D ++ (D :: ds) := by
  cases m with
  | zero => omega
  | succ m' =>
    simp [List.replicate_succ', List.append_assoc]

/-- **Placeholder-Pruning Reduction**: any full `n`-ary tree `T : NaryTree n (Option α)` (`2 ≤ n`)
whose symbol leaves permute nonempty `syms` can be reduced (under nonnegative symbol weights) to a
full `n`-ary tree with the exact minimal placeholder count `NaryTree.placeholderCount n syms.length`
without increasing weighted path length. -/
theorem exists_minimal_placeholders_wpl_le {n : ℕ} {α β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] (hn : 2 ≤ n)
    {w : α → β} {syms : List α} (hne : syms ≠ []) (hw : ∀ a ∈ syms, 0 ≤ w a)
    (T : NaryTree n (Option α)) (hperm : T.symbolLeaves.Perm syms) :
    ∃ T' : NaryTree n (Option α),
      T'.leaves.Perm
        (syms.map some ++ List.replicate (NaryTree.placeholderCount n syms.length) none) ∧
      T'.weightedPathLength (NaryTree.optWeight w) ≤
        T.weightedPathLength (NaryTree.optWeight w) := by
  suffices h : ∀ k (U : NaryTree n (Option α)),
      U.placeholderLeafCount ≤ k →
      U.symbolLeaves.Perm syms →
      ∃ T' : NaryTree n (Option α),
        T'.leaves.Perm
          (syms.map some ++ List.replicate (NaryTree.placeholderCount n syms.length) none) ∧
        T'.weightedPathLength (NaryTree.optWeight w) ≤
          U.weightedPathLength (NaryTree.optWeight w) from
    h T.placeholderLeafCount T le_rfl hperm
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U hUk hUperm
    have h1 : 1 ≤ n := by omega
    by_cases hlt : U.placeholderLeafCount < n - 1
    · have hdvd : n - 1 ∣ syms.length + U.placeholderLeafCount - 1 := by
        have hlen := U.length_leaves_eq_symbol_add_placeholder
        rw [hUperm.length_eq] at hlen
        exact hlen ▸ U.dvd_length_leaves_sub_one h1
      have hs1 : 1 ≤ syms.length := List.length_pos_of_ne_nil hne
      have hpc : U.placeholderLeafCount = NaryTree.placeholderCount n syms.length :=
        NaryTree.placeholderCount_unique hn hs1 hlt hdvd
      refine ⟨U, ?_, le_rfl⟩
      have hlp := list_option_perm_symbol_placeholder U.leaves
      change U.leaves.Perm (U.symbolLeaves.map some ++ List.replicate U.placeholderLeafCount none)
        at hlp
      rw [hpc] at hlp
      exact hlp.trans ((hUperm.map some).append_right _)
    · have hge : n - 1 ≤ U.placeholderLeafCount := by omega
      have hlen_U : U.leaves.length = syms.length + U.placeholderLeafCount := by
        rw [U.length_leaves_eq_symbol_add_placeholder, hUperm.length_eq]
      have hs1 : 1 ≤ syms.length := List.length_pos_of_ne_nil hne
      cases hUc : U with
      | leaf x =>
        have : U.leaves.length = 1 := by simp [hUc]
        omega
      | node ch =>
        let U₁ := rotateDeepestLeft h1 (.node ch)
        rcases exists_leftNaryCherryAtDepth_rotateDeepestLeft h1 ch with ⟨u, C, hC⟩
        rcases hC.leaves_and_depths with ⟨tail, ds, hU₁_leaves, hC_leaves, hU₁_depths, htail_len⟩
        have hU₁_perm_U : U₁.leaves.Perm U.leaves :=
          hUc ▸ leaves_rotateDeepestLeft_perm h1 (.node ch)
        have hU_opt := list_option_perm_symbol_placeholder U.leaves
        change U.leaves.Perm
            (U.symbolLeaves.map some ++ List.replicate U.placeholderLeafCount none) at hU_opt
        have hrep_split : List.replicate U.placeholderLeafCount (none : Option α) =
            List.replicate (n - 1) none ++
              List.replicate (U.placeholderLeafCount - (n - 1)) none := by
          rw [← List.replicate_add, Nat.add_sub_of_le hge]
        let F_rest := U.symbolLeaves.map some ++
          List.replicate (U.placeholderLeafCount - (n - 1)) none
        have hF_nonempty : F_rest ≠ [] := by
          intro hnil
          have hlen0 := congrArg List.length hnil
          simp only [F_rest, List.length_append, List.length_map, List.length_replicate,
            List.length_nil] at hlen0
          have := hUperm.length_eq
          omega
        have hU₁_perm_split : (List.replicate (n - 1) none ++ F_rest).Perm U₁.leaves := by
          have h1' : (List.replicate (n - 1) none ++ F_rest).Perm
              (U.symbolLeaves.map some ++ List.replicate U.placeholderLeafCount none) := by
            dsimp only [F_rest]
            rw [hrep_split, ← List.append_assoc]
            exact (List.perm_append_comm.append_right _).trans (by rw [List.append_assoc])
          exact h1'.trans (hU_opt.symm.trans hU₁_perm_U.symm)
        have hofFn_split : ∃ (u_init : List (Option α)) (u_last : Option α),
            List.ofFn u = u_init ++ [u_last] ∧ u_init.length = n - 1 := by
          have hne_ofFn : List.ofFn u ≠ [] := by
            intro hnil
            have := congrArg List.length hnil
            simp at this
            omega
          refine ⟨(List.ofFn u).dropLast, (List.ofFn u).getLast hne_ofFn,
            (List.dropLast_append_getLast hne_ofFn).symm, ?_⟩
          simp
        rcases hofFn_split with ⟨u_init, u_last, hu_split, hu_init_len⟩
        have hU₁_perm_aug : (List.replicate (n - 1) none ++ F_rest).Perm
            (u_init ++ (u_last :: tail)) := by
          rw [hU₁_leaves, hu_split, List.append_assoc, List.singleton_append] at hU₁_perm_split
          exact hU₁_perm_split
        have hD_aug : ∀ d ∈ (NaryTree.node ch).maxDepth :: ds,
            d ≤ (NaryTree.node ch).maxDepth := by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hds
          · exact le_rfl
          · have hmem_d : d ∈ U₁.leafDepths.map Prod.snd :=
              hU₁_depths ▸ List.mem_append_right _ hds
            rcases List.mem_map.mp hmem_d with ⟨p, hp, rfl⟩
            exact (NaryTree.snd_le_maxDepth_of_mem_leafDepths hp).trans_eq
              (maxDepth_rotateDeepestLeft h1 _)
        have hmin_none : ∀ x ∈ List.replicate (n - 1) (none : Option α),
            ∀ z ∈ F_rest, NaryTree.optWeight w x ≤ NaryTree.optWeight w z := by
          intro x hx z hz
          rw [List.eq_of_mem_replicate hx, NaryTree.optWeight_none]
          rcases List.mem_append.mp hz with hz_sym | hz_none
          · rcases List.mem_map.mp hz_sym with ⟨a, ha, rfl⟩
            exact hw a (hUperm.subset ha)
          · rw [List.eq_of_mem_replicate hz_none, NaryTree.optWeight_none]
        have htail_aug_len : (u_last :: tail).length =
            ((NaryTree.node ch).maxDepth :: ds).length := by
          simp [htail_len]
        rcases exists_perm_tail_zipCost_le_nary (NaryTree.optWeight w)
            (List.length_replicate (n := n - 1) (a := (none : Option α))) hu_init_len
            hU₁_perm_aug hmin_none htail_aug_len hD_aug with
          ⟨tail_aug, htail_aug_perm, hzip_le⟩
        cases hta : tail_aug with
        | nil =>
          exfalso
          have hlen0 := htail_aug_perm.length_eq
          simp only [hta, List.length_nil] at hlen0
          exact hF_nonempty (List.eq_nil_of_length_eq_zero hlen0.symm)
        | cons x tail' =>
          subst hta
          let v : Fin n → Option α := fun i ↦ if i.val + 1 < n then none else x
          have hv_ofFn : List.ofFn v = List.replicate (n - 1) none ++ [x] := by
            refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
            simp only [List.length_ofFn] at hi₁
            simp only [List.getElem_ofFn, v]
            by_cases hi : i + 1 < n
            · simp only [hi, ↓reduceIte]
              rw [List.getElem_append_left (by simp; omega)]
              simp
            · simp only [hi, ↓reduceIte]
              have hieq : i = n - 1 := by omega
              rw [List.getElem_append_right (by simp; omega)]
              simp [hieq]
          have hlen_rel : (List.ofFn v ++ tail').length = U₁.leaves.length := by
            rw [hv_ofFn, List.append_assoc, List.singleton_append]
            have h1' := ((List.Perm.append_left (List.replicate (n - 1) none)
              htail_aug_perm).trans hU₁_perm_aug).length_eq
            rw [hU₁_leaves, hu_split, List.append_assoc, List.singleton_append]
            exact h1'
          rcases relabel_spec (none : Option α) U₁ hlen_rel with ⟨hU'_leaves, hU'_depths⟩
          rcases hC.relabel_spec (none : Option α) v hlen_rel with ⟨C', hC', hC'_leaves⟩
          let U' := relabel (none : Option α) U₁ (List.ofFn v ++ tail')
          have hU'_wpl_le : U'.weightedPathLength (NaryTree.optWeight w) ≤
              (NaryTree.node ch).weightedPathLength (NaryTree.optWeight w) := by
            rw [← weightedPathLength_rotateDeepestLeft h1 (NaryTree.optWeight w) (.node ch),
              NaryTree.weightedPathLength_eq_sum_leafDepths (NaryTree.optWeight w) U',
              NaryTree.weightedPathLength_eq_sum_leafDepths (NaryTree.optWeight w) U₁,
              ← List.zip_unzip U₁.leafDepths, List.unzip_fst, List.unzip_snd,
              NaryTree.map_fst_leafDepths, hU'_depths, hU₁_leaves, hU₁_depths,
              hv_ofFn, hu_split, List.append_assoc, List.append_assoc, List.singleton_append,
              List.singleton_append, replicate_append_cons h1 ds]
            exact hzip_le
          have hsum_v : ∑ i : Fin n, NaryTree.optWeight w (v i) = NaryTree.optWeight w x := by
            have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) :=
              Finset.mem_univ _
            rw [← Finset.add_sum_erase _ _ hlast]
            have hhead_v : NaryTree.optWeight w (v ⟨n - 1, by omega⟩) =
                NaryTree.optWeight w x := by
              have hnot : ¬ (n - 1 + 1 < n) := by omega
              simp [v, hnot]
            have hrest_v : ∑ i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n),
                NaryTree.optWeight w (v i) = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hne_i : i.val ≠ n - 1 := fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv)
              have hlt_i : i.val + 1 < n := by omega
              simp [v, hlt_i]
            rw [hhead_v, hrest_v, add_zero]
          have hcontract_eq : U'.weightedPathLength (NaryTree.optWeight w) =
              (C' x).weightedPathLength (NaryTree.optWeight w) + NaryTree.optWeight w x := by
            simpa [hsum_v] using
              hC'.weightedPathLength_eq_contract_add (NaryTree.optWeight w) (z := x) hsum_v.symm
          have hx_nonneg : 0 ≤ NaryTree.optWeight w x := by
            have hx_F : x ∈ F_rest := htail_aug_perm.subset List.mem_cons_self
            rcases List.mem_append.mp hx_F with hx_sym | hx_none
            · rcases List.mem_map.mp hx_sym with ⟨a, ha, rfl⟩
              exact hw a (hUperm.subset ha)
            · rw [List.eq_of_mem_replicate hx_none, NaryTree.optWeight_none]
          have hCx_wpl_le : (C' x).weightedPathLength (NaryTree.optWeight w) ≤
              (NaryTree.node ch).weightedPathLength (NaryTree.optWeight w) := by
            have hle1 : (C' x).weightedPathLength (NaryTree.optWeight w) ≤
                U'.weightedPathLength (NaryTree.optWeight w) := by
              rw [hcontract_eq]
              exact le_add_of_nonneg_right hx_nonneg
            exact hle1.trans hU'_wpl_le
          have hCx_perm_F : (C' x).leaves.Perm F_rest := hC'_leaves x ▸ htail_aug_perm
          have hCx_sym : (C' x).symbolLeaves.Perm syms := by
            have hfm : F_rest.filterMap id = U.symbolLeaves := by
              simp [F_rest, List.filterMap_append, List.filterMap_map]
            have hp : (C' x).symbolLeaves.Perm (F_rest.filterMap id) :=
              hCx_perm_F.filterMap id
            rw [hfm] at hp
            exact hp.trans hUperm
          have hCx_ph : (C' x).placeholderLeafCount = U.placeholderLeafCount - (n - 1) := by
            have hfp : (C' x).placeholderLeafCount = (F_rest.filter Option.isNone).length :=
              (hCx_perm_F.filter Option.isNone).length_eq
            have hF_none : (F_rest.filter Option.isNone).length =
                U.placeholderLeafCount - (n - 1) := by
              have h1' : (U.symbolLeaves.map some).filter Option.isNone = [] := by
                induction U.symbolLeaves with
                | nil => rfl
                | cons a as iha => simp [iha]
              have h2' : (List.replicate (U.placeholderLeafCount - (n - 1))
                  (none : Option α)).filter Option.isNone =
                  List.replicate (U.placeholderLeafCount - (n - 1)) none := by
                simp
              simp [F_rest, List.filter_append, h1', h2']
            exact hfp.trans hF_none
          have hlt_k : U.placeholderLeafCount - (n - 1) < k := by omega
          rcases ih (U.placeholderLeafCount - (n - 1)) hlt_k (C' x) hCx_ph.le hCx_sym with
            ⟨T', hT'_perm, hT'_le⟩
          exact ⟨T', hT'_perm, hT'_le.trans hCx_wpl_le⟩

end Papers.arxiv_2105_07073
