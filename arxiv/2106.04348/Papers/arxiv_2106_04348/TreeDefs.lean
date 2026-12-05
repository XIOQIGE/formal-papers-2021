module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Lihong Yang, Yunwei
   Huang, Xue Zhu, "Quasi-Stirling Permutations on Multisets", arXiv:2106.04348,
   https://arxiv.org/abs/2106.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import PaperLib.Combinatorics.RecursiveTree.DeweyAddress
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Cyclic Tree Statistics and Yan-Zhu Trees

This module formalizes under standard Lean axioms cyclic descent and ascent statistics,
even-level leaf counts, and Yan-Zhu trees $\mathcal{T}_{\mathcal{M}}$ over canonical ordered
rooted labeled trees (`OrderedTree`) from `stirling-bi-arxiv.tex`
(`arXiv:2106.04348`), Section 2.

## Main declarations

* `Papers.arxiv_2106_04348.IsTreeDescendant`.
* `Papers.arxiv_2106_04348.seqCdes`, `Papers.arxiv_2106_04348.seqCasc`,
  `Papers.arxiv_2106_04348.cdes`, `Papers.arxiv_2106_04348.casc`,
  `Papers.arxiv_2106_04348.eleaf`, `Papers.arxiv_2106_04348.treeFirst`,
  `Papers.arxiv_2106_04348.treeLast`.
* `Papers.arxiv_2106_04348.IsYanZhuTree`, `Papers.arxiv_2106_04348.YanZhuTree`.

## Source correspondence

* Section 2 of `arXiv:2106.04348`.
-/
public section
namespace Papers.arxiv_2106_04348
private theorem nat_le_sum_of_mem {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => nomatch h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have := ih h'; simp; omega
private theorem nat_list_sum_eq_zero_iff {xs : List ℕ} : xs.sum = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp, ← ih]; omega
private theorem mem_multiset_listSum {α : Type*} {x : α} {L : List (Multiset α)} :
    x ∈ L.sum ↔ ∃ M ∈ L, x ∈ M := by
  induction L with | nil => simp | cons A As ih => simp [ih, or_and_right, exists_or]
private theorem list_sum_flatMap {γ : Type*} (L : List γ) (g : γ → List ℕ) :
    (L.flatMap g).sum = (L.map fun x ↦ (g x).sum).sum := by
  induction L with | nil => simp | cons a as ih => simp [ih]

/-! ### Ancestor-Descendant Prefix Relation on Tree Positions -/

/-- `IsTreeDescendant u v` holds when vertex position `v` is a descendant of `u` (`u <+: v`). -/
@[expose] def IsTreeDescendant (u v : List ℕ) : Prop := u <+: v
theorem isTreeDescendant_def (u v : List ℕ) : IsTreeDescendant u v ↔ u <+: v := Iff.rfl
@[simp, grind =] theorem isTreeDescendant_iff_prefix (u v : List ℕ) :
    IsTreeDescendant u v ↔ u <+: v := Iff.rfl
instance instDecidableIsTreeDescendant (u v : List ℕ) : Decidable (IsTreeDescendant u v) :=
  inferInstanceAs (Decidable (u <+: v))
theorem IsTreeDescendant.refl (u : List ℕ) : IsTreeDescendant u u := List.prefix_refl u
theorem IsTreeDescendant.trans {u v w : List ℕ}
    (h₁ : IsTreeDescendant u v) (h₂ : IsTreeDescendant v w) : IsTreeDescendant u w :=
  List.IsPrefix.trans h₁ h₂
theorem IsTreeDescendant.antisymm {u v : List ℕ}
    (h₁ : IsTreeDescendant u v) (h₂ : IsTreeDescendant v u) : u = v :=
  List.IsPrefix.eq_of_length h₁ (Nat.le_antisymm h₁.length_le h₂.length_le)
theorem isTreeDescendant_nil (v : List ℕ) : IsTreeDescendant [] v := List.nil_prefix
theorem isTreeDescendant_iff_exists_mem_subtreeAt {α : Type*} {T : OrderedTree α} {u v : List ℕ}
    (hu : u ∈ T.positions) (hv : v ∈ T.positions) :
    IsTreeDescendant u v ↔ ∃ q ∈ (T.subtreeAtPos u).positions, v = u ++ q :=
  ⟨fun ⟨q, hq⟩ ↦ ⟨q, (OrderedTree.mem_positions_append_iff hu q).mp (hq ▸ hv), hq.symm⟩,
    fun ⟨q, _, hq⟩ ↦ ⟨q, hq.symm⟩⟩

/-! ### Cyclic Descents and Cyclic Ascents on Sequences -/

/-- Number of cyclic descents (`s[i] > s[i + 1]` cyclically) in a sequence `s`. -/
def seqCdes (s : List ℕ) : ℕ := (s.zip (s.rotate 1)).countP fun p ↦ decide (p.2 < p.1)
/-- Number of cyclic ascents (`s[i] < s[i + 1]` cyclically) in a sequence `s`. -/
def seqCasc (s : List ℕ) : ℕ := (s.zip (s.rotate 1)).countP fun p ↦ decide (p.1 < p.2)
theorem seqCdes_def (s : List ℕ) :
    seqCdes s = (s.zip (s.rotate 1)).countP fun p ↦ decide (p.2 < p.1) := by rfl
theorem seqCasc_def (s : List ℕ) :
    seqCasc s = (s.zip (s.rotate 1)).countP fun p ↦ decide (p.1 < p.2) := by rfl
@[simp] theorem seqCdes_nil : seqCdes [] = 0 := by rfl
@[simp] theorem seqCasc_nil : seqCasc [] = 0 := by rfl
private def seqCrel (r : ℕ → ℕ → Prop) [DecidableRel r] (s : List ℕ) : ℕ :=
  (s.zip (s.rotate 1)).countP fun p ↦ decide (r p.1 p.2)
private theorem seqCdes_eq_seqCrel (s : List ℕ) : seqCdes s = seqCrel (fun x y ↦ y < x) s := by rfl
private theorem seqCasc_eq_seqCrel (s : List ℕ) : seqCasc s = seqCrel (· < ·) s := by rfl
private def linRel (r : ℕ → ℕ → Prop) [DecidableRel r] : List ℕ → ℕ
  | [] | [_] => 0 | x :: y :: rest => (if r x y then 1 else 0) + linRel r (y :: rest)
private theorem zip_countP_eq_linRel (r : ℕ → ℕ → Prop) [DecidableRel r] :
    ∀ (a b : ℕ) (xs : List ℕ),
      ((a :: xs).zip (xs ++ [b])).countP (fun p ↦ decide (r p.1 p.2)) = linRel r (a :: xs ++ [b])
  | a, b, [] => by simp [linRel]
  | a, b, c :: cs => by
    simp only [List.cons_append, List.zip_cons_cons, List.countP_cons, decide_eq_true_eq,
      zip_countP_eq_linRel r c b cs, linRel]; omega
private theorem seqCrel_cons_eq_linRel (r : ℕ → ℕ → Prop) [DecidableRel r] (a : ℕ) (xs : List ℕ) :
    seqCrel r (a :: xs) = linRel r (a :: xs ++ [a]) := by
  simp only [seqCrel, List.rotate_cons_succ, List.rotate_zero]; exact zip_countP_eq_linRel r a a xs
private theorem linRel_append_cons (r : ℕ → ℕ → Prop) [DecidableRel r] :
    ∀ (u : List ℕ) (x : ℕ) (v : List ℕ),
      linRel r (u ++ x :: v) = linRel r (u ++ [x]) + linRel r (x :: v)
  | [], _, _ | [_], _, _ => by simp [linRel]
  | y :: z :: u', x, v => by
    change (if r y z then 1 else 0) + linRel r ((z :: u') ++ x :: v) =
      (if r y z then 1 else 0) + linRel r ((z :: u') ++ [x]) + linRel r (x :: v)
    rw [linRel_append_cons r (z :: u') x v]; omega
private theorem seqCrel_rotate (r : ℕ → ℕ → Prop) [DecidableRel r] (hr : ∀ x, ¬ r x x)
    (s : List ℕ) (k : ℕ) : seqCrel r (s.rotate k) = seqCrel r s := by
  have h1 : ∀ t : List ℕ, seqCrel r (t.rotate 1) = seqCrel r t := fun t ↦ by
    rcases t with _ | ⟨a, _ | ⟨b, ys⟩⟩
    · rfl
    · simp [seqCrel_cons_eq_linRel, linRel, hr a]
    · rw [List.rotate_cons_succ, List.rotate_zero, seqCrel_cons_eq_linRel]
      change seqCrel r (b :: (ys ++ [a])) = _; rw [seqCrel_cons_eq_linRel]
      rw [show b :: (ys ++ [a]) ++ [b] = (b :: ys) ++ a :: [b] by simp,
        show a :: b :: ys ++ [a] = [a] ++ b :: (ys ++ [a]) by simp,
        linRel_append_cons, linRel_append_cons]; exact Nat.add_comm _ _
  induction k generalizing s with
  | zero => simp
  | succ n ih => rw [← List.rotate_rotate, h1, ih s]
private theorem seqCrel_map_of_iff (r : ℕ → ℕ → Prop) [DecidableRel r] (s : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, r (f x) (f y) ↔ r x y) : seqCrel r (s.map f) = seqCrel r s := by
  simp only [seqCrel, ← List.map_rotate, List.zip_map, List.countP_map]
  refine List.countP_congr fun ⟨x, y⟩ hp ↦ ?_
  simp only [Function.comp_apply, Prod.map_apply, decide_eq_true_eq]
  exact hf x (List.of_mem_zip hp).1 y (List.mem_rotate.mp (List.of_mem_zip hp).2)
private theorem seqCrel_replicate (r : ℕ → ℕ → Prop) [DecidableRel r] (hr : ∀ x, ¬ r x x)
    (m a : ℕ) : seqCrel r (List.replicate m a) = 0 := by
  simp only [seqCrel, List.rotate_replicate, List.countP_eq_zero, decide_eq_true_eq]
  intro ⟨x, y⟩ hxy; rcases List.of_mem_zip hxy with ⟨hx, hy⟩
  rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]; exact hr a
@[simp] theorem seqCdes_singleton (a : ℕ) : seqCdes [a] = 0 := by
  rw [seqCdes_eq_seqCrel, seqCrel_cons_eq_linRel]; simp [linRel]
@[simp] theorem seqCasc_singleton (a : ℕ) : seqCasc [a] = 0 := by
  rw [seqCasc_eq_seqCrel, seqCrel_cons_eq_linRel]; simp [linRel]
theorem seqCdes_pair (a b : ℕ) :
    seqCdes [a, b] = (if b < a then 1 else 0) + (if a < b then 1 else 0) := by
  rw [seqCdes_eq_seqCrel, seqCrel_cons_eq_linRel]; simp [linRel]
theorem seqCasc_pair (a b : ℕ) :
    seqCasc [a, b] = (if a < b then 1 else 0) + (if b < a then 1 else 0) := by
  rw [seqCasc_eq_seqCrel, seqCrel_cons_eq_linRel]; simp [linRel]
@[simp] theorem seqCdes_replicate (m a : ℕ) : seqCdes (List.replicate m a) = 0 :=
  seqCrel_replicate (fun x y ↦ y < x) (fun _ ↦ Nat.lt_irrefl _) m a
@[simp] theorem seqCasc_replicate (m a : ℕ) : seqCasc (List.replicate m a) = 0 :=
  seqCrel_replicate (· < ·) (fun _ ↦ Nat.lt_irrefl _) m a
@[simp] theorem seqCdes_rotate (s : List ℕ) (k : ℕ) : seqCdes (s.rotate k) = seqCdes s :=
  seqCrel_rotate (fun x y ↦ y < x) (fun _ ↦ Nat.lt_irrefl _) s k
@[simp] theorem seqCasc_rotate (s : List ℕ) (k : ℕ) : seqCasc (s.rotate k) = seqCasc s :=
  seqCrel_rotate (· < ·) (fun _ ↦ Nat.lt_irrefl _) s k
theorem seqCdes_map_of_lt_iff (s : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, f x < f y ↔ x < y) : seqCdes (s.map f) = seqCdes s :=
  seqCrel_map_of_iff (fun x y ↦ y < x) s f (fun x hx y hy ↦ hf y hy x hx)
theorem seqCasc_map_of_lt_iff (s : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, f x < f y ↔ x < y) : seqCasc (s.map f) = seqCasc s :=
  seqCrel_map_of_iff (· < ·) s f hf
theorem seqCdes_map_pred_of_not_mem {s : List ℕ} {a : ℕ} (ha : a ∉ s) :
    seqCdes (s.map (fun x ↦ if x = a + 1 then a else x)) = seqCdes s := by
  refine seqCdes_map_of_lt_iff s _ fun x hx y hy ↦ ?_
  have : x ≠ a := fun h ↦ ha (h ▸ hx); have : y ≠ a := fun h ↦ ha (h ▸ hy); split_ifs <;> omega
theorem seqCasc_map_pred_of_not_mem {s : List ℕ} {a : ℕ} (ha : a ∉ s) :
    seqCasc (s.map (fun x ↦ if x = a + 1 then a else x)) = seqCasc s := by
  refine seqCasc_map_of_lt_iff s _ fun x hx y hy ↦ ?_
  have : x ≠ a := fun h ↦ ha (h ▸ hx); have : y ≠ a := fun h ↦ ha (h ▸ hy); split_ifs <;> omega
theorem seqCdes_map_sub_one_of_not_mem {s : List ℕ} {j : ℕ} (hj : 1 ≤ j) (hjm : j - 1 ∉ s) :
    seqCdes (s.map (fun x ↦ if x = j then j - 1 else x)) = seqCdes s := by
  conv_lhs => rw [show j = (j - 1) + 1 by omega]
  exact seqCdes_map_pred_of_not_mem hjm
theorem seqCasc_map_sub_one_of_not_mem {s : List ℕ} {j : ℕ} (hj : 1 ≤ j) (hjm : j - 1 ∉ s) :
    seqCasc (s.map (fun x ↦ if x = j then j - 1 else x)) = seqCasc s := by
  conv_lhs => rw [show j = (j - 1) + 1 by omega]
  exact seqCasc_map_pred_of_not_mem hjm
theorem seqCdes_map_succ_of_not_mem {s : List ℕ} {a : ℕ} (ha : a + 1 ∉ s) :
    seqCdes (s.map (fun x ↦ if x = a then a + 1 else x)) = seqCdes s := by
  refine seqCdes_map_of_lt_iff s _ fun x hx y hy ↦ ?_
  have : x ≠ a + 1 := fun h ↦ ha (h ▸ hx); have : y ≠ a + 1 := fun h ↦ ha (h ▸ hy)
  split_ifs <;> omega
theorem seqCasc_map_succ_of_not_mem {s : List ℕ} {a : ℕ} (ha : a + 1 ∉ s) :
    seqCasc (s.map (fun x ↦ if x = a then a + 1 else x)) = seqCasc s := by
  refine seqCasc_map_of_lt_iff s _ fun x hx y hy ↦ ?_
  have : x ≠ a + 1 := fun h ↦ ha (h ▸ hx); have : y ≠ a + 1 := fun h ↦ ha (h ▸ hy)
  split_ifs <;> omega

/-! ### Tree Statistics: `cdes`, `casc`, `eleaf`, `treeFirst`, `treeLast` -/

/-- Local cyclic descents at a vertex labeled `lbl` with direct children `cs`. -/
def vertexCdes (lbl : ℕ) (cs : List (OrderedTree ℕ)) : ℕ :=
  seqCdes (lbl :: cs.map OrderedTree.label)
/-- Local cyclic ascents at a vertex labeled `lbl` with direct children `cs`. -/
def vertexCasc (lbl : ℕ) (cs : List (OrderedTree ℕ)) : ℕ :=
  seqCasc (lbl :: cs.map OrderedTree.label)
theorem vertexCdes_def (lbl : ℕ) (cs : List (OrderedTree ℕ)) :
    vertexCdes lbl cs = seqCdes (lbl :: cs.map OrderedTree.label) := by rfl
theorem vertexCasc_def (lbl : ℕ) (cs : List (OrderedTree ℕ)) :
    vertexCasc lbl cs = seqCasc (lbl :: cs.map OrderedTree.label) := by rfl
@[simp] theorem vertexCdes_nil (lbl : ℕ) : vertexCdes lbl [] = 0 := by simp [vertexCdes]
@[simp] theorem vertexCasc_nil (lbl : ℕ) : vertexCasc lbl [] = 0 := by simp [vertexCasc]
/-- Total number of cyclic descents $\mathrm{cdes}(T)$ summed over all vertices of `T`. -/
def cdes : OrderedTree ℕ → ℕ | .node lbl cs => vertexCdes lbl cs + go cs
where go : List (OrderedTree ℕ) → ℕ | [] => 0 | c :: cs => cdes c + go cs
/-- Total number of cyclic ascents $\mathrm{casc}(T)$ summed over all vertices of `T`. -/
def casc : OrderedTree ℕ → ℕ | .node lbl cs => vertexCasc lbl cs + go cs
where go : List (OrderedTree ℕ) → ℕ | [] => 0 | c :: cs => casc c + go cs
@[simp, grind =] theorem cdes_node (lbl : ℕ) (cs : List (OrderedTree ℕ)) :
    cdes (.node lbl cs) = vertexCdes lbl cs + (cs.map cdes).sum := by
  simp only [cdes]; congr 1; induction cs with | nil => rfl | cons c cs' ih => simp [cdes.go, ih]
@[simp, grind =] theorem casc_node (lbl : ℕ) (cs : List (OrderedTree ℕ)) :
    casc (.node lbl cs) = vertexCasc lbl cs + (cs.map casc).sum := by
  simp only [casc]; congr 1; induction cs with | nil => rfl | cons c cs' ih => simp [casc.go, ih]
theorem cdes_def (T : OrderedTree ℕ) :
    cdes T = vertexCdes T.label T.children + (T.children.map cdes).sum := by cases T; simp
theorem casc_def (T : OrderedTree ℕ) :
    casc T = vertexCasc T.label T.children + (T.children.map casc).sum := by cases T; simp
theorem cdes_leaf (lbl : ℕ) : cdes (.node lbl []) = 0 := by simp
theorem casc_leaf (lbl : ℕ) : casc (.node lbl []) = 0 := by simp
private theorem sum_vertex_positions (f : List ℕ → ℕ) (stat : OrderedTree ℕ → ℕ)
    (hstat : ∀ lbl cs, stat (.node lbl cs) =
      f (lbl :: cs.map OrderedTree.label) + (cs.map stat).sum) (T : OrderedTree ℕ) :
    stat T = (T.positions.map fun p ↦
      f (T.labelAtPos p :: (T.subtreeAtPos p).children.map OrderedTree.label)).sum := by
  induction T using OrderedTree.ind with
  | node lbl cs ih =>
    rw [hstat]; simp only [OrderedTree.positions_node, List.map_cons, OrderedTree.labelAtPos_nil,
      OrderedTree.label_node, OrderedTree.subtreeAtPos_nil, OrderedTree.children_node,
      List.sum_cons, List.map_flatMap, List.map_map]
    congr 1; rw [list_sum_flatMap]; congr 1
    apply List.ext_getElem (by simp); intro i _ h₂
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    have hi : i < (OrderedTree.node lbl cs).children.length := by simpa using h₂
    rw [ih cs[i] (List.getElem_mem (by simpa using h₂))]; congr 1
    refine List.map_congr_left fun q _ ↦ ?_
    simp only [Function.comp_apply, OrderedTree.labelAtPos_cons_of_lt _ hi,
      OrderedTree.subtreeAtPos_cons_of_lt _ hi, OrderedTree.children_node]; rfl
theorem cdes_eq_sum_positions (T : OrderedTree ℕ) :
    cdes T = (T.positions.map fun p ↦
      seqCdes (T.labelAtPos p :: (T.subtreeAtPos p).children.map OrderedTree.label)).sum :=
  sum_vertex_positions seqCdes cdes (fun lbl cs ↦ by rw [cdes_node, vertexCdes_def]) T
theorem casc_eq_sum_positions (T : OrderedTree ℕ) :
    casc T = (T.positions.map fun p ↦
      seqCasc (T.labelAtPos p :: (T.subtreeAtPos p).children.map OrderedTree.label)).sum :=
  sum_vertex_positions seqCasc casc (fun lbl cs ↦ by rw [casc_node, vertexCasc_def]) T

/-- Parity-tracked auxiliary count of leaves at even (`b = true`) or odd (`b = false`) level. -/
def eleafAux {α : Type*} : Bool → OrderedTree α → ℕ
  | b, .node _ [] => if b then 1 else 0 | b, .node _ (c :: cs) => eleafAux (!b) c + go (!b) cs
where go : Bool → List (OrderedTree α) → ℕ | _, [] => 0 | b, d :: ds => eleafAux b d + go b ds
private theorem eleafAux_go_eq {α : Type*} (b : Bool) (cs : List (OrderedTree α)) :
    eleafAux.go b cs = (cs.map (eleafAux b)).sum := by
  induction cs with | nil => rfl | cons d ds ih => simp [eleafAux.go, ih]
/-- Number of leaves of an ordered tree `T` that lie at even level. -/
def eleaf {α : Type*} (T : OrderedTree α) : ℕ := eleafAux true T
theorem eleaf_def {α : Type*} (T : OrderedTree α) : eleaf T = eleafAux true T := by rfl
@[simp, grind =] theorem eleaf_leaf {α : Type*} (lbl : α) : eleaf (.node lbl []) = 1 := by rfl
@[simp] theorem eleaf_relabelRoot {α : Type*} (a : α) (T : OrderedTree α) :
    eleaf (T.relabelRoot a) = eleaf T := by
  rcases T with ⟨lbl, _ | ⟨c, cs⟩⟩ <;> rw [OrderedTree.relabelRoot_node] <;> rfl
private theorem eleafAux_false {α : Type*} (T : OrderedTree α) :
    eleafAux false T = (T.children.map eleaf).sum := by
  rcases T with ⟨lbl, _ | ⟨c, cs⟩⟩
  · rfl
  · simp only [eleafAux, Bool.not_false, eleafAux_go_eq, OrderedTree.children_node,
      List.map_cons, List.sum_cons]; rfl
theorem eleaf_node_of_ne_nil {α : Type*} (lbl : α) {cs : List (OrderedTree α)} (hcs : cs ≠ []) :
    eleaf (.node lbl cs) = (cs.map fun c ↦ (c.children.map eleaf).sum).sum := by
  rcases cs with _ | ⟨c, cs'⟩
  · exact absurd rfl hcs
  · simp only [eleaf, eleafAux, Bool.not_true, eleafAux_go_eq, List.map_cons, List.sum_cons]
    rw [eleafAux_false, List.map_congr_left fun d _ ↦ eleafAux_false d]
@[simp] theorem eleaf_node_cons {α : Type*} (lbl : α) (c : OrderedTree α)
    (cs : List (OrderedTree α)) : eleaf (.node lbl (c :: cs)) =
      (c.children.map eleaf).sum + (cs.map fun d ↦ (d.children.map eleaf).sum).sum := by
  rw [eleaf_node_of_ne_nil lbl (List.cons_ne_nil c cs), List.map_cons, List.sum_cons]
private theorem eleafAux_eq_length_filter_positions {α : Type*} (b : Bool) (T : OrderedTree α) :
    eleafAux b T = (T.positions.filter fun p ↦ decide
      ((if b then Even p.length else Odd p.length) ∧ (T.subtreeAtPos p).children = [])).length := by
  induction T using OrderedTree.ind generalizing b with
  | node lbl cs ih =>
    rcases cs with _ | ⟨c, cs'⟩
    · cases b <;> simp [eleafAux]
    · simp only [eleafAux, eleafAux_go_eq, OrderedTree.positions_node, List.filter_cons,
        List.length_nil, OrderedTree.subtreeAtPos_nil, OrderedTree.children_node, reduceCtorEq,
        and_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_flatMap,
        List.length_flatMap]
      rw [← List.sum_cons, ← List.map_cons]; congr 1
      apply List.ext_getElem (by simp); intro i _ h₂
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.filter_map,
        List.length_map]
      have hi : i < (OrderedTree.node lbl (c :: cs')).children.length := by simpa using h₂
      rw [ih ((c :: cs')[i]) (List.getElem_mem (by simpa using h₂)) (!b)]; congr 1
      refine List.filter_congr fun q _ ↦ ?_
      simp only [Function.comp_apply, List.length_cons, OrderedTree.subtreeAtPos_cons_of_lt _ hi,
        OrderedTree.children_node]
      cases b <;> simp [Nat.even_add_one, Nat.odd_add_one] <;> rfl
theorem eleaf_eq_length_filter_positions {α : Type*} (T : OrderedTree α) :
    eleaf T = (T.positions.filter fun p ↦
      decide (Even p.length ∧ (T.subtreeAtPos p).children = [])).length :=
  eleafAux_eq_length_filter_positions true T

/-- Root label of the leftmost child of the root of `T` (`0` if `T` is a leaf). -/
def treeFirst (T : OrderedTree ℕ) : ℕ := (T.children.map OrderedTree.label).headD 0
/-- Root label of the rightmost child of the root of `T` (`0` if `T` is a leaf). -/
def treeLast (T : OrderedTree ℕ) : ℕ := (T.children.map OrderedTree.label).getLastD 0
theorem treeFirst_def (T : OrderedTree ℕ) :
    treeFirst T = (T.children.map OrderedTree.label).headD 0 := by rfl
theorem treeLast_def (T : OrderedTree ℕ) :
    treeLast T = (T.children.map OrderedTree.label).getLastD 0 := by rfl
@[simp, grind =] theorem treeFirst_leaf (lbl : ℕ) : treeFirst (.node lbl []) = 0 := by rfl
@[simp, grind =] theorem treeLast_leaf (lbl : ℕ) : treeLast (.node lbl []) = 0 := by rfl
@[simp, grind =] theorem treeFirst_node_cons (lbl : ℕ) (c : OrderedTree ℕ)
    (cs : List (OrderedTree ℕ)) : treeFirst (.node lbl (c :: cs)) = c.label := by rfl
@[simp] theorem treeLast_node_cons_cons (lbl : ℕ) (c d : OrderedTree ℕ)
    (cs : List (OrderedTree ℕ)) :
    treeLast (.node lbl (c :: d :: cs)) = treeLast (.node lbl (d :: cs)) := by rfl
@[simp] theorem treeFirst_relabelRoot (a : ℕ) (T : OrderedTree ℕ) :
    treeFirst (T.relabelRoot a) = treeFirst T := by cases T; simp [treeFirst]
@[simp] theorem treeLast_relabelRoot (a : ℕ) (T : OrderedTree ℕ) :
    treeLast (T.relabelRoot a) = treeLast T := by cases T; simp [treeLast]
theorem treeLast_node_cons (lbl : ℕ) (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    treeLast (.node lbl (c :: cs)) = ((c :: cs).getLast (List.cons_ne_nil c cs)).label := by
  induction cs generalizing c with
  | nil => rfl
  | cons d cs' ih => rw [treeLast_node_cons_cons, ih d, List.getLast_cons (List.cons_ne_nil d cs')]
theorem treeFirst_pos_of_children_ne_nil {T : OrderedTree ℕ} (hcs : T.children ≠ [])
    (hpos : ∀ c ∈ T.children, 0 < c.label) : 0 < treeFirst T := by
  rcases T with ⟨lbl, _ | ⟨c, cs⟩⟩
  · exact absurd rfl hcs
  · exact hpos c (by simp)
theorem treeLast_pos_of_children_ne_nil {T : OrderedTree ℕ} (hcs : T.children ≠ [])
    (hpos : ∀ c ∈ T.children, 0 < c.label) : 0 < treeLast T := by
  rcases T with ⟨lbl, _ | ⟨c, cs⟩⟩
  · exact absurd rfl hcs
  · rw [treeLast_node_cons]; exact hpos _ (List.getLast_mem (List.cons_ne_nil c cs))

/-! ### Root-Step Recurrence Lemmas for `cdes`, `casc`, and `eleaf` -/

private theorem linRel_cons_append_singleton (r : ℕ → ℕ → Prop) [DecidableRel r] :
    ∀ (f : ℕ) (rest : List ℕ) (x : ℕ), linRel r (f :: rest ++ [x]) =
      linRel r (f :: rest) + if r ((f :: rest).getLast (List.cons_ne_nil f rest)) x then 1 else 0
  | f, [], x => by change (if r f x then 1 else 0) + 0 = 0 + if r f x then 1 else 0; omega
  | f, d :: ds, x => by
    have hne : f :: d :: ds ≠ [] := List.cons_ne_nil f (d :: ds)
    change (if r f d then 1 else 0) + linRel r (d :: ds ++ [x]) = (if r f d then 1 else 0) +
      linRel r (d :: ds) + if r ((f :: d :: ds).getLast hne) x then 1 else 0
    rw [List.getLast_cons (List.cons_ne_nil d ds), linRel_cons_append_singleton r d ds x,
      Nat.add_assoc]
private theorem seqCrel_vertex_cons (r : ℕ → ℕ → Prop) [DecidableRel r]
    (x : ℕ) (c : OrderedTree ℕ) (cs : List (OrderedTree ℕ)) :
    seqCrel r (x :: (c :: cs).map OrderedTree.label) =
      (if r x c.label then 1 else 0) + linRel r (c.label :: cs.map OrderedTree.label) +
        (if r (treeLast (.node 0 (c :: cs))) x then 1 else 0) := by
  have hlast : (c.label :: cs.map OrderedTree.label).getLast (List.cons_ne_nil _ _) =
      treeLast (.node 0 (c :: cs)) := by
    induction cs generalizing c with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map_cons, List.getLast_cons (List.cons_ne_nil _ _), treeLast_node_cons_cons, ih d]
  rw [List.map_cons, seqCrel_cons_eq_linRel]
  change (if r x c.label then 1 else 0) + linRel r (c.label :: cs.map _ ++ [x]) = _
  rw [linRel_cons_append_singleton, hlast, Nat.add_assoc]
private theorem cdes_relabelRoot_zero_aux {g : OrderedTree ℕ} {r : ℕ} (hr : g.label = r)
    (hcs : g.children ≠ []) (hpos : ∀ c ∈ g.children, 0 < c.label) :
    1 ≤ cdes (g.relabelRoot 0) ∧ cdes g = cdes (g.relabelRoot 0) - 1 +
      (if treeFirst (g.relabelRoot 0) < r then 1 else 0) +
      (if r < treeLast (g.relabelRoot 0) then 1 else 0) := by
  rcases g with ⟨lbl, _ | ⟨c, cs⟩⟩
  · exact absurd rfl hcs
  · simp only [OrderedTree.label_node] at hr; subst lbl
    have hl : 0 < treeLast (.node 0 (c :: cs)) := by
      rw [treeLast_node_cons]; exact hpos _ (List.getLast_mem (List.cons_ne_nil c cs))
    simp only [OrderedTree.relabelRoot_node, cdes_node, vertexCdes_def, seqCdes_eq_seqCrel,
      seqCrel_vertex_cons, treeFirst_node_cons, Nat.not_lt_zero, hl, ↓reduceIte]; omega
private theorem casc_relabelRoot_zero_aux {g : OrderedTree ℕ} {r : ℕ} (hr : g.label = r)
    (hcs : g.children ≠ []) (hpos : ∀ c ∈ g.children, 0 < c.label) :
    1 ≤ casc (g.relabelRoot 0) ∧ casc g = casc (g.relabelRoot 0) - 1 +
      (if r < treeFirst (g.relabelRoot 0) then 1 else 0) +
      (if treeLast (g.relabelRoot 0) < r then 1 else 0) := by
  rcases g with ⟨lbl, _ | ⟨c, cs⟩⟩
  · exact absurd rfl hcs
  · simp only [OrderedTree.label_node] at hr; subst lbl
    have hf : 0 < c.label := hpos c (by simp)
    simp only [OrderedTree.relabelRoot_node, casc_node, vertexCasc_def, seqCasc_eq_seqCrel,
      seqCrel_vertex_cons, treeFirst_node_cons, Nat.not_lt_zero, hf, ↓reduceIte]; omega
theorem one_le_cdes_relabelRoot_zero {g : OrderedTree ℕ} (hcs : g.children ≠ [])
    (hpos : ∀ c ∈ g.children, 0 < c.label) : 1 ≤ cdes (g.relabelRoot 0) :=
  (cdes_relabelRoot_zero_aux rfl hcs hpos).1
theorem one_le_casc_relabelRoot_zero {g : OrderedTree ℕ} (hcs : g.children ≠ [])
    (hpos : ∀ c ∈ g.children, 0 < c.label) : 1 ≤ casc (g.relabelRoot 0) :=
  (casc_relabelRoot_zero_aux rfl hcs hpos).1
theorem cdes_eq_of_relabelRoot_zero {g : OrderedTree ℕ} {r : ℕ} (hr : g.label = r)
    (hcs : g.children ≠ []) (hpos : ∀ c ∈ g.children, 0 < c.label) :
    cdes g = cdes (g.relabelRoot 0) - 1 + (if treeFirst (g.relabelRoot 0) < r then 1 else 0) +
      (if r < treeLast (g.relabelRoot 0) then 1 else 0) :=
  (cdes_relabelRoot_zero_aux hr hcs hpos).2
theorem casc_eq_of_relabelRoot_zero {g : OrderedTree ℕ} {r : ℕ} (hr : g.label = r)
    (hcs : g.children ≠ []) (hpos : ∀ c ∈ g.children, 0 < c.label) :
    casc g = casc (g.relabelRoot 0) - 1 + (if r < treeFirst (g.relabelRoot 0) then 1 else 0) +
      (if treeLast (g.relabelRoot 0) < r then 1 else 0) :=
  (casc_relabelRoot_zero_aux hr hcs hpos).2
private theorem map_rootLabel_eq_replicate {r : ℕ} {grandcs : List (OrderedTree ℕ)}
    (hg_root : ∀ g ∈ grandcs, g.label = r) :
    r :: grandcs.map OrderedTree.label = List.replicate (grandcs.length + 1) r := by
  simp only [List.replicate_succ, List.cons.injEq, true_and]
  apply List.ext_getElem (by simp); intro i h₁ _
  simp [hg_root (grandcs[i]'(by simpa using h₁)) (List.getElem_mem _)]
private theorem sum_grandcs_stat {r : ℕ} (stat term : OrderedTree ℕ → ℕ)
    (hleaf : ∀ lbl, stat (.node lbl []) = 0)
    (hstep : ∀ g, g.children ≠ [] → (∀ h ∈ g.children, 0 < h.label) →
      g.label = r → stat g = term g)
    {grandcs : List (OrderedTree ℕ)} (hg_root : ∀ g ∈ grandcs, g.label = r)
    (hg_pos : ∀ g ∈ grandcs, ∀ h ∈ g.children, 0 < h.label) :
    (grandcs.map stat).sum =
      ((grandcs.filter (fun g ↦ decide (1 < g.nodeCount))).map term).sum := by
  induction grandcs with
  | nil => simp
  | cons g gs ih =>
    have ih' := ih (fun x hx ↦ hg_root x (List.mem_cons_of_mem g hx))
      (fun x hx ↦ hg_pos x (List.mem_cons_of_mem g hx))
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hgt : 1 < g.nodeCount
    · simp only [hgt, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, ← ih']
      have hne_cs : g.children ≠ [] := fun h ↦ by
        have := (OrderedTree.nodeCount_eq_one_iff g).mpr h; omega
      exact congrArg (· + _) (hstep g hne_cs
        (hg_pos g (List.mem_cons_self ..)) (hg_root g (List.mem_cons_self ..)))
    · have hcs_nil : g.children = [] := (OrderedTree.nodeCount_eq_one_iff g).mp
        (by have := g.one_le_nodeCount; omega)
      rcases g with ⟨glbl, gcs⟩; simp only [OrderedTree.children_node] at hcs_nil
      subst hcs_nil; simp [hleaf glbl, ih']
private theorem sum_grandcs_eleaf (grandcs : List (OrderedTree ℕ)) :
    (grandcs.map eleaf).sum = (grandcs.filter (fun g ↦ decide (g.nodeCount = 1))).length +
      ((grandcs.filter (fun g ↦ decide (1 < g.nodeCount))).map fun g ↦
        eleaf (g.relabelRoot 0)).sum := by
  induction grandcs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h1 : g.nodeCount = 1
    · have hcs_nil : g.children = [] := (OrderedTree.nodeCount_eq_one_iff g).mp h1
      rcases g with ⟨glbl, gcs⟩; simp only [OrderedTree.children_node] at hcs_nil; subst hcs_nil
      simp only [OrderedTree.nodeCount_leaf, Nat.lt_irrefl, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, eleaf_leaf, ih]; omega
    · have hgt : 1 < g.nodeCount := by have := g.one_le_nodeCount; omega
      simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, hgt, decide_true,
        List.map_cons, List.sum_cons, eleaf_relabelRoot, ih]; omega
private theorem seqCrel_zero_cons_cons (rel : ℕ → ℕ → Prop) [DecidableRel rel]
    (r c : ℕ) (xs : List ℕ) :
    seqCrel rel (0 :: r :: c :: xs) + (if rel 0 c then 1 else 0) =
      seqCrel rel (0 :: c :: xs) + (if rel 0 r then 1 else 0) + (if rel r c then 1 else 0) := by
  simp only [seqCrel_cons_eq_linRel, List.cons_append, linRel]; omega

/-- Root-step recurrences for `cdes`, `casc`, and `eleaf` on `node 0 (node r grandcs :: rest)`. -/
theorem cdes_node_zero_cons {r : ℕ} {grandcs rest : List (OrderedTree ℕ)}
    (hr : 0 < r) (hg_root : ∀ g ∈ grandcs, g.label = r)
    (hg_pos : ∀ g ∈ grandcs, ∀ h ∈ g.children, 0 < h.label)
    (hrest_pos : ∀ c ∈ rest, 0 < c.label) :
    cdes (.node 0 (.node r grandcs :: rest)) =
      cdes (.node 0 rest) + (if treeFirst (.node 0 rest) < r then 1 else 0) +
        ((grandcs.filter (fun g ↦ decide (1 < g.nodeCount))).map fun g ↦
          cdes (g.relabelRoot 0) - 1 + (if treeFirst (g.relabelRoot 0) < r then 1 else 0) +
            (if r < treeLast (g.relabelRoot 0) then 1 else 0)).sum := by
  have hv_root : vertexCdes 0 (.node r grandcs :: rest) =
      vertexCdes 0 rest + (if treeFirst (.node 0 rest) < r then 1 else 0) := by
    rcases rest with _ | ⟨c, cs'⟩
    · simp [vertexCdes_def, seqCdes_pair, hr]
    · have := seqCrel_zero_cons_cons (fun x y ↦ y < x) r c.label (cs'.map OrderedTree.label)
      simp only [vertexCdes_def, List.map_cons, OrderedTree.label_node, seqCdes_eq_seqCrel,
        treeFirst_node_cons, Nat.not_lt_zero, ↓reduceIte] at this ⊢; omega
  have hv_r : vertexCdes r grandcs = 0 := by
    rw [vertexCdes_def, map_rootLabel_eq_replicate hg_root, seqCdes_replicate]
  have hgrand := sum_grandcs_stat (r := r) cdes _ cdes_leaf
    (fun g hne hp hrt ↦ cdes_eq_of_relabelRoot_zero hrt hne hp) hg_root hg_pos
  simp only [cdes_node, List.map_cons, List.sum_cons, hv_root, hv_r, hgrand]; omega
theorem cdes_node_zero_leaf_cons {r : ℕ} {rest : List (OrderedTree ℕ)}
    (hr : 0 < r) (hrest_pos : ∀ c ∈ rest, 0 < c.label) :
    cdes (.node 0 (.node r [] :: rest)) =
      cdes (.node 0 rest) + (if treeFirst (.node 0 rest) < r then 1 else 0) := by
  simpa using cdes_node_zero_cons (grandcs := []) hr (by simp) (by simp) hrest_pos
private theorem casc_node_zero_cons_aux {r : ℕ} {grandcs rest : List (OrderedTree ℕ)}
    (hr : 0 < r) (hg_root : ∀ g ∈ grandcs, g.label = r)
    (hg_pos : ∀ g ∈ grandcs, ∀ h ∈ g.children, 0 < h.label)
    (hrest_pos : ∀ c ∈ rest, 0 < c.label) :
    casc (.node 0 (.node r grandcs :: rest)) =
      (if rest = [] then 1
       else casc (.node 0 rest) + (if r < treeFirst (.node 0 rest) then 1 else 0)) +
      ((grandcs.filter (fun g ↦ decide (1 < g.nodeCount))).map fun g ↦
        casc (g.relabelRoot 0) - 1 + (if r < treeFirst (g.relabelRoot 0) then 1 else 0) +
          (if treeLast (g.relabelRoot 0) < r then 1 else 0)).sum := by
  have hv_r : vertexCasc r grandcs = 0 := by
    rw [vertexCasc_def, map_rootLabel_eq_replicate hg_root, seqCasc_replicate]
  have hgrand := sum_grandcs_stat (r := r) casc _ casc_leaf
    (fun g hne hp hrt ↦ casc_eq_of_relabelRoot_zero hrt hne hp) hg_root hg_pos
  rcases rest with _ | ⟨c, cs'⟩
  · have hv_root : vertexCasc 0 [.node r grandcs] = 1 := by simp [vertexCasc_def, seqCasc_pair, hr]
    simp [casc_node, hv_root, hv_r, hgrand]
  · have hc_pos : 0 < c.label := hrest_pos c (List.mem_cons_self ..)
    have hv_root : vertexCasc 0 (.node r grandcs :: c :: cs') =
        vertexCasc 0 (c :: cs') + (if r < treeFirst (.node 0 (c :: cs')) then 1 else 0) := by
      have := seqCrel_zero_cons_cons (· < ·) r c.label (cs'.map OrderedTree.label)
      simp only [vertexCasc_def, List.map_cons, OrderedTree.label_node, seqCasc_eq_seqCrel,
        treeFirst_node_cons, hr, hc_pos, ↓reduceIte] at this ⊢; omega
    simp only [casc_node, List.map_cons, List.sum_cons, reduceCtorEq, ↓reduceIte,
      hv_root, hv_r, hgrand]; omega
theorem casc_node_zero_cons_of_ne_nil {r : ℕ} {grandcs rest : List (OrderedTree ℕ)}
    (hr : 0 < r) (hrest : rest ≠ []) (hg_root : ∀ g ∈ grandcs, g.label = r)
    (hg_pos : ∀ g ∈ grandcs, ∀ h ∈ g.children, 0 < h.label)
    (hrest_pos : ∀ c ∈ rest, 0 < c.label) :
    casc (.node 0 (.node r grandcs :: rest)) =
      casc (.node 0 rest) + (if r < treeFirst (.node 0 rest) then 1 else 0) +
        ((grandcs.filter (fun g ↦ decide (1 < g.nodeCount))).map fun g ↦
          casc (g.relabelRoot 0) - 1 + (if r < treeFirst (g.relabelRoot 0) then 1 else 0) +
            (if treeLast (g.relabelRoot 0) < r then 1 else 0)).sum := by
  simpa [hrest] using casc_node_zero_cons_aux hr hg_root hg_pos hrest_pos
theorem casc_node_zero_singleton {r : ℕ} {grandcs : List (OrderedTree ℕ)}
    (hr : 0 < r) (hg_root : ∀ g ∈ grandcs, g.label = r)
    (hg_pos : ∀ g ∈ grandcs, ∀ h ∈ g.children, 0 < h.label) :
    casc (.node 0 [.node r grandcs]) =
      1 + ((grandcs.filter (fun g ↦ decide (1 < g.nodeCount))).map fun g ↦
        casc (g.relabelRoot 0) - 1 + (if r < treeFirst (g.relabelRoot 0) then 1 else 0) +
          (if treeLast (g.relabelRoot 0) < r then 1 else 0)).sum := by
  simpa using casc_node_zero_cons_aux (rest := []) hr hg_root hg_pos (by simp)
theorem casc_node_zero_leaf_cons_of_ne_nil {r : ℕ} {rest : List (OrderedTree ℕ)}
    (hr : 0 < r) (hrest : rest ≠ []) (hrest_pos : ∀ c ∈ rest, 0 < c.label) :
    casc (.node 0 (.node r [] :: rest)) =
      casc (.node 0 rest) + (if r < treeFirst (.node 0 rest) then 1 else 0) := by
  simpa using casc_node_zero_cons_of_ne_nil (grandcs := []) hr hrest (by simp) (by simp) hrest_pos
theorem casc_node_zero_leaf_singleton {r : ℕ} (hr : 0 < r) :
    casc (.node 0 [.node r []]) = 1 := by
  simpa using casc_node_zero_singleton (grandcs := []) hr (by simp) (by simp)
theorem eleaf_node_zero_cons_of_ne_nil (r : ℕ) (grandcs : List (OrderedTree ℕ))
    {rest : List (OrderedTree ℕ)} (hrest : rest ≠ []) :
    eleaf (.node 0 (.node r grandcs :: rest)) = eleaf (.node 0 rest) +
      (grandcs.filter (fun g ↦ decide (g.nodeCount = 1))).length +
      ((grandcs.filter (fun g ↦ decide (1 < g.nodeCount))).map fun g ↦
        eleaf (g.relabelRoot 0)).sum := by
  rw [eleaf_node_cons, ← eleaf_node_of_ne_nil 0 hrest, OrderedTree.children_node, sum_grandcs_eleaf]
  omega
theorem eleaf_node_zero_singleton (r : ℕ) (grandcs : List (OrderedTree ℕ)) :
    eleaf (.node 0 [.node r grandcs]) =
      (grandcs.filter (fun g ↦ decide (g.nodeCount = 1))).length +
        ((grandcs.filter (fun g ↦ decide (1 < g.nodeCount))).map fun g ↦
          eleaf (g.relabelRoot 0)).sum := by
  rw [eleaf_node_cons, List.map_nil, List.sum_nil, Nat.add_zero, OrderedTree.children_node,
    sum_grandcs_eleaf]
theorem eleaf_node_zero_leaf_cons_of_ne_nil (r : ℕ) {rest : List (OrderedTree ℕ)}
    (hrest : rest ≠ []) : eleaf (.node 0 (.node r [] :: rest)) = eleaf (.node 0 rest) := by
  simpa using eleaf_node_zero_cons_of_ne_nil r [] hrest
theorem eleaf_node_zero_leaf_singleton (r : ℕ) : eleaf (.node 0 [.node r []]) = 0 := by simp

/-! ### Yan-Zhu Ordered Labeled Trees $\mathcal{T}_{\mathcal{M}}$ -/

/-- Predicate characterizing $\mathcal{T}_{\mathcal{M}}$: vertex labels equal `0 ::ₘ M`, root label
is `0`, and every odd-level vertex labeled `i` has `M.count i - 1` children, all labeled `i`. -/
def IsYanZhuTree (M : Multiset ℕ) (T : OrderedTree ℕ) : Prop :=
  T.labels = 0 ::ₘ M ∧ T.label = 0 ∧
  ∀ p ∈ T.positions, Odd p.length →
    (T.subtreeAtPos p).children.length = M.count (T.labelAtPos p) - 1 ∧
    ∀ c ∈ (T.subtreeAtPos p).children, c.label = T.labelAtPos p
theorem isYanZhuTree_def (M : Multiset ℕ) (T : OrderedTree ℕ) :
    IsYanZhuTree M T ↔ T.labels = 0 ::ₘ M ∧ T.label = 0 ∧
      ∀ p ∈ T.positions, Odd p.length →
        (T.subtreeAtPos p).children.length = M.count (T.labelAtPos p) - 1 ∧
        ∀ c ∈ (T.subtreeAtPos p).children, c.label = T.labelAtPos p := Iff.rfl
instance instDecidablePredIsYanZhuTree (M : Multiset ℕ) : DecidablePred (IsYanZhuTree M) :=
  fun T ↦ decidable_of_iff _ (isYanZhuTree_def M T).symm

/-- The type $\mathcal{T}_{\mathcal{M}}$ of Yan-Zhu ordered labeled trees on a multiset `M`. -/
@[expose] def YanZhuTree (M : Multiset ℕ) : Type := { T : OrderedTree ℕ // IsYanZhuTree M T }
instance instDecidableEqYanZhuTree (M : Multiset ℕ) : DecidableEq (YanZhuTree M) :=
  inferInstanceAs (DecidableEq { T : OrderedTree ℕ // IsYanZhuTree M T })
@[ext] theorem YanZhuTree.ext {M : Multiset ℕ} {T₁ T₂ : YanZhuTree M} (h : T₁.val = T₂.val) :
    T₁ = T₂ := Subtype.ext h
@[simp] theorem isYanZhuTree_zero_iff (T : OrderedTree ℕ) : IsYanZhuTree 0 T ↔ T = .node 0 [] := by
  refine ⟨fun ⟨hlbl, hroot, _⟩ ↦ ?_, ?_⟩
  · have hcard : T.nodeCount = 1 := by rw [← T.card_labels, hlbl]; simp
    rw [← T.node_label_children, hroot, (OrderedTree.nodeCount_eq_one_iff T).mp hcard]
  · rintro rfl; refine ⟨by simp, rfl, fun p hp hodd ↦ ?_⟩
    simp only [OrderedTree.positions_leaf, List.mem_singleton] at hp; subst hp; simp at hodd

namespace IsYanZhuTree
theorem labels_eq {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T) :
    T.labels = 0 ::ₘ M := hT.1
theorem rootLabel_eq {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T) :
    T.label = 0 := hT.2.1
theorem odd_children_length {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    {p : List ℕ} (hp : p ∈ T.positions) (hodd : Odd p.length) :
    (T.subtreeAtPos p).children.length = M.count (T.labelAtPos p) - 1 := (hT.2.2 p hp hodd).1
theorem odd_child_rootLabel {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    {p : List ℕ} (hp : p ∈ T.positions) (hodd : Odd p.length)
    {c : OrderedTree ℕ} (hc : c ∈ (T.subtreeAtPos p).children) :
    c.label = T.labelAtPos p := (hT.2.2 p hp hodd).2 c hc
theorem numVertices_eq {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T) :
    T.nodeCount = M.card + 1 := by rw [← T.card_labels, hT.labels_eq, Multiset.card_cons]
theorem erase_zero_labels {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T) :
    T.labels.erase 0 = M := by rw [hT.labels_eq, Multiset.erase_cons_head]
theorem sum_children_labels {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T) :
    (T.children.map OrderedTree.labels).sum = M := by
  rcases T with ⟨lbl, cs⟩; have h0 : lbl = 0 := hT.rootLabel_eq; subst h0
  have hl := hT.labels_eq; rw [OrderedTree.labels_node_listSum] at hl
  exact (Multiset.cons_inj_right 0).mp hl
theorem labelAt_mem_of_ne_nil {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    {p : List ℕ} (hp : p ∈ T.positions) (hne : p ≠ []) : T.labelAtPos p ∈ M := by
  rw [← hT.erase_zero_labels, ← hT.rootLabel_eq]
  exact OrderedTree.labelAtPos_mem_erase_label_of_ne_nil hp hne
theorem labelAt_pos_of_ne_nil {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    (hM : ∀ x ∈ M, 0 < x) {p : List ℕ} (hp : p ∈ T.positions) (hne : p ≠ []) :
    0 < T.labelAtPos p := hM _ (hT.labelAt_mem_of_ne_nil hp hne)
private theorem child_pos_labelAt {T : OrderedTree ℕ} {p : List ℕ} (hp : p ∈ T.positions)
    {i : ℕ} (hi : i < (T.subtreeAtPos p).children.length) :
    p ++ [i] ∈ T.positions ∧ T.labelAtPos (p ++ [i]) = ((T.subtreeAtPos p).children[i]).label :=
  ⟨(OrderedTree.mem_positions_append_iff hp _).mpr
    ((OrderedTree.cons_mem_positions_iff _ i []).mpr ⟨hi, OrderedTree.nil_mem_positions _⟩),
   by rw [OrderedTree.labelAtPos_append hp, OrderedTree.labelAtPos_cons_of_lt _ hi,
        OrderedTree.labelAtPos_nil]⟩
theorem child_rootLabel_pos {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    (hM : ∀ x ∈ M, 0 < x) {p : List ℕ} (hp : p ∈ T.positions)
    {c : OrderedTree ℕ} (hc : c ∈ (T.subtreeAtPos p).children) : 0 < c.label := by
  rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
  rcases child_pos_labelAt hp hi with ⟨hm, hl⟩
  exact hl ▸ hT.labelAt_pos_of_ne_nil hM hm (by simp)

/-- **Positive even-level parent law**: non-root even-level vertices share their parent's label. -/
theorem dropLast_odd_of_even_of_ne_nil {M : Multiset ℕ} {T : OrderedTree ℕ}
    (hT : IsYanZhuTree M T) {p : List ℕ} (hp : p ∈ T.positions) (heven : Even p.length)
    (hne : p ≠ []) :
    p.dropLast ∈ T.positions ∧ Odd p.dropLast.length ∧
      T.labelAtPos p = T.labelAtPos p.dropLast := by
  have hu : p.dropLast ∈ T.positions := OrderedTree.dropLast_mem_positions hp
  have hlen : p.dropLast.length + 1 = p.length := by
    have := List.length_pos_of_ne_nil hne; rw [List.length_dropLast]; omega
  have hodd : Odd p.dropLast.length := by
    rw [← hlen, Nat.even_add_one, Nat.not_even_iff_odd] at heven; exact heven
  exact ⟨hu, hodd, (OrderedTree.labelAtPos_def T p).trans
    (hT.odd_child_rootLabel hu hodd (OrderedTree.subtreeAtPos_mem_children_dropLast hp hne))⟩
theorem labelAt_even_eq_dropLast {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    {p : List ℕ} (hp : p ∈ T.positions) (heven : Even p.length) (hne : p ≠ []) :
    T.labelAtPos p = T.labelAtPos p.dropLast := (hT.dropLast_odd_of_even_of_ne_nil hp heven hne).2.2
theorem even_parent_law {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    (hM : ∀ x ∈ M, 0 < x) {p : List ℕ} (hp : p ∈ T.positions) (heven : Even p.length)
    (hne : p ≠ []) : T.labelAtPos p = T.labelAtPos p.dropLast ∧ 0 < T.labelAtPos p :=
  ⟨hT.labelAt_even_eq_dropLast hp heven hne, hT.labelAt_pos_of_ne_nil hM hp hne⟩
private theorem even_labelAt_iff_odd_parent {M : Multiset ℕ} {T : OrderedTree ℕ}
    (hT : IsYanZhuTree M T) {x : ℕ} (hx : 0 < x) (q : List ℕ) :
    (q ∈ T.positions ∧ Even q.length ∧ T.labelAtPos q = x) ↔
      ∃ u i, (u ∈ T.positions ∧ Odd u.length ∧ T.labelAtPos u = x) ∧
        i < M.count x - 1 ∧ q = u ++ [i] := by
  constructor
  · rintro ⟨hq_mem, hq_even, hq_lbl⟩
    have hq_ne : q ≠ [] := by
      rintro rfl; have := hT.rootLabel_eq; simp only [OrderedTree.labelAtPos_nil] at hq_lbl; omega
    rcases hT.dropLast_odd_of_even_of_ne_nil hq_mem hq_even hq_ne with ⟨hu_mem, hu_odd, heq_lbl⟩
    have hcat : q.dropLast ++ [q.getLast hq_ne] = q := List.dropLast_append_getLast hq_ne
    have hu_lbl : T.labelAtPos q.dropLast = x := heq_lbl.symm.trans hq_lbl
    have hmem_i : [q.getLast hq_ne] ∈ (T.subtreeAtPos q.dropLast).positions := by
      rw [← OrderedTree.mem_positions_append_iff hu_mem, hcat]; exact hq_mem
    rcases (OrderedTree.cons_mem_positions_iff _ (q.getLast hq_ne) []).mp hmem_i with ⟨hi_cs, _⟩
    have hlen_cs := hT.odd_children_length hu_mem hu_odd; rw [hu_lbl] at hlen_cs
    exact ⟨q.dropLast, q.getLast hq_ne, ⟨hu_mem, hu_odd, hu_lbl⟩, by omega, hcat.symm⟩
  · rintro ⟨u, i, ⟨hu_mem, hu_odd, hu_lbl⟩, hi_lt, rfl⟩
    have hlen_cs := hT.odd_children_length hu_mem hu_odd; rw [hu_lbl] at hlen_cs
    have hi_cs : i < (T.subtreeAtPos u).children.length := by omega
    rcases child_pos_labelAt hu_mem hi_cs with ⟨hq_mem, hq_lbl⟩
    refine ⟨hq_mem, ?_,
      hq_lbl.trans ((hT.odd_child_rootLabel hu_mem hu_odd (List.getElem_mem hi_cs)).trans hu_lbl)⟩
    rw [List.length_append, List.length_singleton, Nat.even_add_one, Nat.not_even_iff_odd]
    exact hu_odd

/-- **Unique odd-vertex theorem**: every `x ∈ M` (with `∀ y ∈ M, 0 < y`) appears at a unique
odd-level vertex position in `T.positions`. -/
theorem existsUnique_odd_position {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    (hM : ∀ y ∈ M, 0 < y) {x : ℕ} (hx : x ∈ M) :
    ∃! p, p ∈ T.positions ∧ Odd p.length ∧ T.labelAtPos p = x := by
  have hx_pos : 0 < x := hM x hx; have hx_cnt : 0 < M.count x := Multiset.count_pos.mpr hx
  let oddSet := T.positions.toFinset.filter (fun u ↦ Odd u.length ∧ T.labelAtPos u = x)
  let evenSet := T.positions.toFinset.filter (fun q ↦ Even q.length ∧ T.labelAtPos q = x)
  let allSet := T.positions.toFinset.filter (fun p ↦ T.labelAtPos p = x)
  have hdisj : Disjoint oddSet evenSet := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
    (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hp₁).2.1) (Finset.mem_filter.mp hp₂).2.1
  have hunion : oddSet ∪ evenSet = allSet := by
    ext p; simp only [oddSet, evenSet, allSet, Finset.mem_union, Finset.mem_filter]
    rcases Nat.even_or_odd p.length with he | ho
    · exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.2⟩) (fun h2 ↦ ⟨h2.1, h2.2.2⟩),
        fun ⟨hp, hl⟩ ↦ Or.inr ⟨hp, he, hl⟩⟩
    · exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.2⟩) (fun h2 ↦ ⟨h2.1, h2.2.2⟩),
        fun ⟨hp, hl⟩ ↦ Or.inl ⟨hp, ho, hl⟩⟩
  have hall_card : allSet.card = M.count x := by
    have hflt : allSet = (T.positions.filter (fun p ↦ decide (T.labelAtPos p = x))).toFinset := by
      ext p; simp [allSet]
    rw [hflt, List.toFinset_card_of_nodup (T.positions_nodup.filter _),
      ← OrderedTree.count_labels_eq_length_filter_positions, hT.labels_eq,
      Multiset.count_cons_of_ne (by omega)]
  have heven_eq : evenSet = (oddSet ×ˢ Finset.range (M.count x - 1)).image
      (fun ui ↦ ui.1 ++ [ui.2]) := by
    ext q; simp only [evenSet, oddSet, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
      List.mem_toFinset, Finset.mem_range, Prod.exists, hT.even_labelAt_iff_odd_parent hx_pos]
    exact ⟨fun ⟨u, i, h1, h2, h3⟩ ↦ ⟨u, i, ⟨h1, h2⟩, h3.symm⟩,
      fun ⟨u, i, ⟨h1, h2⟩, h3⟩ ↦ ⟨u, i, h1, h2, h3.symm⟩⟩
  have hinj : Function.Injective (fun ui : List ℕ × ℕ ↦ ui.1 ++ [ui.2]) :=
    fun ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ heq ↦ by
      have hu : u₁ = u₂ := by simpa using congrArg List.dropLast heq
      subst hu; injection List.append_cancel_left heq with hi'; exact Prod.ext rfl hi'
  have heven_card : evenSet.card = oddSet.card * (M.count x - 1) := by
    rw [heven_eq, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range]
  have hmul : oddSet.card * M.count x = 1 * M.count x := by
    have hsum : oddSet.card + evenSet.card = M.count x := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hall_card]
    calc oddSet.card * M.count x = oddSet.card * (1 + (M.count x - 1)) := by congr 1; omega
      _ = oddSet.card + oddSet.card * (M.count x - 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 1 * M.count x := by rw [← heven_card, hsum, Nat.one_mul]
  rcases Finset.card_eq_one.mp (Nat.eq_of_mul_eq_mul_right hx_cnt hmul) with ⟨p, hp_set⟩
  have hp_in : p ∈ oddSet := by rw [hp_set]; simp
  simp only [oddSet, Finset.mem_filter, List.mem_toFinset] at hp_in
  refine ⟨p, ⟨hp_in.1, hp_in.2.1, hp_in.2.2⟩, fun q ⟨hq₁, hq₂, hq₃⟩ ↦ ?_⟩
  have hq_in : q ∈ oddSet := by simp [oddSet, hq₁, hq₂, hq₃]
  rw [hp_set, Finset.mem_singleton] at hq_in; exact hq_in

theorem odd_position_unique {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    (hM : ∀ y ∈ M, 0 < y) {p₁ p₂ : List ℕ} (hp₁ : p₁ ∈ T.positions) (ho₁ : Odd p₁.length)
    (hp₂ : p₂ ∈ T.positions) (ho₂ : Odd p₂.length) (hlbl : T.labelAtPos p₁ = T.labelAtPos p₂) :
    p₁ = p₂ := by
  have hne : p₁ ≠ [] := by rintro rfl; simp at ho₁
  rcases hT.existsUnique_odd_position hM (hT.labelAt_mem_of_ne_nil hp₁ hne) with ⟨p, _, huniq⟩
  exact (huniq p₁ ⟨hp₁, ho₁, rfl⟩).trans (huniq p₂ ⟨hp₂, ho₂, hlbl.symm⟩).symm

/-- **Sibling even-vertices characterization** and descendant/nodup corollaries. -/
theorem even_position_iff {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    (hM : ∀ y ∈ M, 0 < y) {p : List ℕ} (hp : p ∈ T.positions) (hodd : Odd p.length)
    (q : List ℕ) : (q ∈ T.positions ∧ Even q.length ∧ T.labelAtPos q = T.labelAtPos p) ↔
      ∃ i < M.count (T.labelAtPos p) - 1, q = p ++ [i] := by
  have hp_ne : p ≠ [] := by rintro rfl; simp at hodd
  rw [hT.even_labelAt_iff_odd_parent (hT.labelAt_pos_of_ne_nil hM hp hp_ne)]
  exact ⟨fun ⟨u, i, ⟨hu, ho, hl⟩, hi, hq⟩ ↦
      ⟨i, hi, (hT.odd_position_unique hM hu ho hp hodd hl) ▸ hq⟩,
    fun ⟨i, hi, hq⟩ ↦ ⟨p, i, ⟨hp, hodd, rfl⟩, hi, hq⟩⟩
theorem odd_position_prefix_of_labelAt_eq {M : Multiset ℕ} {T : OrderedTree ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ y ∈ M, 0 < y) {p w : List ℕ}
    (hp : p ∈ T.positions) (ho : Odd p.length) (hw : w ∈ T.positions)
    (hlbl : T.labelAtPos w = T.labelAtPos p) : IsTreeDescendant p w := by
  rcases Nat.even_or_odd w.length with he | ho_w
  · rcases (hT.even_position_iff hM hp ho w).mp ⟨hw, he, hlbl⟩ with ⟨i, _, rfl⟩; exact ⟨[i], rfl⟩
  · rw [hT.odd_position_unique hM hw ho_w hp ho hlbl]; exact IsTreeDescendant.refl p
theorem filter_even_positions_eq {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    (hM : ∀ y ∈ M, 0 < y) {p : List ℕ} (hp : p ∈ T.positions) (hodd : Odd p.length) :
    T.positions.filter (fun q ↦ decide (Even q.length ∧ T.labelAtPos q = T.labelAtPos p)) =
      (List.range (M.count (T.labelAtPos p) - 1)).map (fun i ↦ p ++ [i]) := by
  have hlen_cs := hT.odd_children_length hp hodd
  rw [← hlen_cs, ← OrderedTree.filter_positions_children T hp]
  refine List.filter_congr fun q hq ↦ ?_; simp only [decide_eq_decide, hlen_cs]
  exact ⟨fun ⟨he, hl⟩ ↦ (hT.even_position_iff hM hp hodd q).mp ⟨hq, he, hl⟩,
    fun h ↦ let ⟨_, he, hl⟩ := (hT.even_position_iff hM hp hodd q).mpr h; ⟨he, hl⟩⟩
theorem nodup_even_children_rootLabel {M : Multiset ℕ} {T : OrderedTree ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ y ∈ M, 0 < y) {e : List ℕ}
    (he : e ∈ T.positions) (heven : Even e.length) :
    ((T.subtreeAtPos e).children.map OrderedTree.label).Nodup ∧
      ∀ c ∈ (T.subtreeAtPos e).children, 0 < c.label := by
  refine ⟨List.nodup_iff_injective_getElem.mpr fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hlbl ↦ ?_,
    fun c hc ↦ hT.child_rootLabel_pos hM he hc⟩
  simp only [List.length_map] at hi₁ hi₂; simp only [List.getElem_map] at hlbl
  rcases child_pos_labelAt he hi₁ with ⟨hm₁, hl₁⟩; rcases child_pos_labelAt he hi₂ with ⟨hm₂, hl₂⟩
  have ho : ∀ j, Odd (e ++ [j]).length := fun j ↦ by
    rw [List.length_append, List.length_singleton, Nat.odd_add_one, Nat.not_odd_iff_even]
    exact heven
  have heq := List.append_cancel_left
    (hT.odd_position_unique hM hm₁ (ho i₁) hm₂ (ho i₂) (hl₁.trans (hlbl.trans hl₂.symm)))
  injection heq with hi_eq; exact Fin.ext hi_eq

/-! ### Root-Leftmost-Child Recursive Decomposition and Constructor -/

private theorem multiset_count_listSum (Ms : List (Multiset ℕ)) (x : ℕ) :
    Ms.sum.count x = (Ms.map (Multiset.count x)).sum := by
  induction Ms with | nil => simp | cons A As ih => simp [ih]
private theorem listSum_count_eq_zero_iff {Ms : List (Multiset ℕ)} {x : ℕ} :
    Ms.sum.count x = 0 ↔ ∀ Mᵢ ∈ Ms, x ∉ Mᵢ := by
  simp [multiset_count_listSum, nat_list_sum_eq_zero_iff, Multiset.count_eq_zero]
private theorem multiset_count_listSum_eq_getElem {Ms : List (Multiset ℕ)} {i : ℕ}
    (hi : i < Ms.length) {x : ℕ}
    (hoth : ∀ (j : ℕ) (hj : j < Ms.length), j ≠ i → Ms[j].count x = 0) :
    Ms.sum.count x = Ms[i].count x := by
  induction Ms generalizing i with
  | nil => nomatch hi
  | cons A As ih =>
    rcases i with _ | i'
    · have hz : (As.map (Multiset.count x)).sum = 0 := nat_list_sum_eq_zero_iff.mpr fun v hv ↦ by
        rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
        simp only [List.length_map] at hk; simp only [List.getElem_map]
        exact hoth (k + 1) (by simp; omega) (by omega)
      rw [List.sum_cons, Multiset.count_add, multiset_count_listSum, hz]; simp
    · have hA0 : A.count x = 0 := hoth 0 (by simp) (by omega)
      rw [List.sum_cons, Multiset.count_add, hA0, Nat.zero_add]
      exact ih (Nat.lt_of_succ_lt_succ hi) (fun j hj hji ↦ hoth (j + 1) (by simp; omega) (by omega))
private theorem sum_grandcs_labels_eq {r : ℕ} {grandcs : List (OrderedTree ℕ)}
    (hg_root : ∀ g ∈ grandcs, g.label = r) :
    (grandcs.map OrderedTree.labels).sum = Multiset.replicate grandcs.length r +
      (grandcs.map fun g ↦ (g.relabelRoot 0).labels.erase 0).sum := by
  induction grandcs with
  | nil => simp
  | cons g gs ih =>
    have hgr : g.label = r := hg_root g (List.mem_cons_self ..)
    have hgl : g.labels = r ::ₘ (g.relabelRoot 0).labels.erase 0 := by
      rcases g with ⟨glbl, gcs⟩; simp only [OrderedTree.label_node] at hgr; subst hgr; simp
    rw [List.map_cons, List.sum_cons, List.length_cons, Multiset.replicate_succ,
      ih (fun x hx ↦ hg_root x (List.mem_cons_of_mem g hx)), hgl, List.map_cons, List.sum_cons]
    simp [add_left_comm]
private theorem count_Ms_M₀_of_disj {M M₀ : Multiset ℕ} {k r : ℕ} {Ms : List (Multiset ℕ)}
    (hM_eq : M = Multiset.replicate k r + Ms.sum + M₀)
    (hr_Ms : ∀ Mᵢ ∈ Ms, r ∉ Mᵢ) (hr_M₀ : r ∉ M₀)
    (hdisj_Ms : ∀ (i j : ℕ) (hi : i < Ms.length) (hj : j < Ms.length),
      i ≠ j → ∀ x, Ms[i].count x ≠ 0 → Ms[j].count x = 0)
    (hdisj_M₀ : ∀ Mᵢ ∈ Ms, ∀ x, Mᵢ.count x ≠ 0 → M₀.count x = 0) :
    (∀ (i : ℕ) (hi : i < Ms.length) {x : ℕ}, x ∈ Ms[i] → M.count x = Ms[i].count x) ∧
      (∀ {x : ℕ}, x ∈ M₀ → M.count x = M₀.count x) := by
  refine ⟨fun i hi {x} hx ↦ ?_, fun {x} hx ↦ ?_⟩
  · have hx_nz : Ms[i].count x ≠ 0 := Multiset.count_ne_zero.mpr hx
    have hxr : x ≠ r := fun h ↦ hr_Ms Ms[i] (List.getElem_mem hi) (h ▸ hx)
    have hsum := multiset_count_listSum_eq_getElem hi
      (fun j hj hji ↦ hdisj_Ms i j hi hj hji.symm x hx_nz)
    rw [hM_eq, Multiset.count_add, Multiset.count_add, Multiset.count_replicate, hsum,
      hdisj_M₀ Ms[i] (List.getElem_mem hi) x hx_nz]; simp [hxr.symm]
  · have hxr : x ≠ r := fun h ↦ hr_M₀ (h ▸ hx)
    have hsum : Ms.sum.count x = 0 := listSum_count_eq_zero_iff.mpr fun Mᵢ hMᵢ hxm ↦
      Multiset.count_ne_zero.mpr hx (hdisj_M₀ Mᵢ hMᵢ x (Multiset.count_ne_zero.mpr hxm))
    rw [hM_eq, Multiset.count_add, Multiset.count_add, Multiset.count_replicate, hsum]
    simp [hxr.symm]
private theorem odd_cond_of_subtreeAt_eq {M₁ M₂ : Multiset ℕ} {T₁ T₂ : OrderedTree ℕ}
    {p₁ p₂ : List ℕ} (hT₂ : IsYanZhuTree M₂ T₂) (hp₂ : p₂ ∈ T₂.positions) (ho₂ : Odd p₂.length)
    (hsub : T₁.subtreeAtPos p₁ = T₂.subtreeAtPos p₂)
    (hcnt : M₁.count (T₂.labelAtPos p₂) = M₂.count (T₂.labelAtPos p₂)) :
    (T₁.subtreeAtPos p₁).children.length = M₁.count (T₁.labelAtPos p₁) - 1 ∧
      ∀ c ∈ (T₁.subtreeAtPos p₁).children, c.label = T₁.labelAtPos p₁ := by
  have hlbl : T₁.labelAtPos p₁ = T₂.labelAtPos p₂ := by
    rw [OrderedTree.labelAtPos_def, OrderedTree.labelAtPos_def, hsub]
  rw [hsub, hlbl, hcnt]
  exact ⟨hT₂.odd_children_length hp₂ ho₂, fun c hc ↦ hT₂.odd_child_rootLabel hp₂ ho₂ hc⟩
private theorem grandchild_subtree {r : ℕ} {grandcs rest : List (OrderedTree ℕ)} {i : ℕ}
    (hi : i < grandcs.length) {q : List ℕ} (hq : q ∈ grandcs[i].positions) (hq_odd : Odd q.length)
    (a : ℕ) :
    let T := OrderedTree.node 0 (.node r grandcs :: rest)
    0 :: i :: q ∈ T.positions ∧ Odd (0 :: i :: q).length ∧ q ≠ [] ∧
      T.subtreeAtPos (0 :: i :: q) = (grandcs[i].relabelRoot a).subtreeAtPos q := by
  intro T; have hq_ne : q ≠ [] := by rintro rfl; simp at hq_odd
  have h0_lt : 0 < T.children.length := by simp [T]
  have hi' : i < (T.children[0]).children.length := by simpa [T] using hi
  refine ⟨(OrderedTree.cons_mem_positions_iff T 0 _).mpr
    ⟨h0_lt, (OrderedTree.cons_mem_positions_iff _ i q).mpr ⟨hi', hq⟩⟩,
    by simp only [List.length_cons, Nat.odd_add_one, Nat.not_odd_iff_even, Nat.not_even_iff_odd]
       exact hq_odd, hq_ne, ?_⟩
  rw [OrderedTree.subtreeAtPos_cons_of_lt T h0_lt, OrderedTree.subtreeAtPos_cons_of_lt _ hi']
  exact (OrderedTree.subtreeAtPos_relabelRoot_of_mem_of_ne_nil a hq hq_ne).symm
private theorem sibling_subtree (c₀ : OrderedTree ℕ) (T₀ : OrderedTree ℕ) {m : ℕ}
    (hm : m < T₀.children.length) {q : List ℕ} (hq : q ∈ (T₀.children[m]).positions) :
    let T := OrderedTree.node 0 (c₀ :: T₀.children)
    (m + 1) :: q ∈ T.positions ∧ m :: q ∈ T₀.positions ∧
      T.subtreeAtPos ((m + 1) :: q) = T₀.subtreeAtPos (m :: q) := by
  intro T; have hm1 : m + 1 < T.children.length := by simp [T]; omega
  refine ⟨(OrderedTree.cons_mem_positions_iff T (m + 1) q).mpr ⟨hm1, hq⟩,
    (OrderedTree.cons_mem_positions_iff T₀ m q).mpr ⟨hm, hq⟩, ?_⟩
  rw [OrderedTree.subtreeAtPos_cons_of_lt T hm1, OrderedTree.subtreeAtPos_cons_of_lt T₀ hm]; rfl

/-- **Converse constructor for Yan-Zhu trees**. -/
theorem mk_cons {r : ℕ} {Ms : List (Multiset ℕ)} {T's : List (OrderedTree ℕ)}
    {M₀ : Multiset ℕ} {T₀ : OrderedTree ℕ} (hlen : Ms.length = T's.length)
    (hT's : ∀ (i : ℕ) (hi : i < T's.length), IsYanZhuTree (Ms[i]'(hlen ▸ hi)) T's[i])
    (hT₀ : IsYanZhuTree M₀ T₀) (hr_Ms : ∀ Mᵢ ∈ Ms, r ∉ Mᵢ) (hr_M₀ : r ∉ M₀)
    (hdisj_Ms : ∀ (i j : ℕ) (hi : i < Ms.length) (hj : j < Ms.length),
      i ≠ j → ∀ x, Ms[i].count x ≠ 0 → Ms[j].count x = 0)
    (hdisj_M₀ : ∀ Mᵢ ∈ Ms, ∀ x, Mᵢ.count x ≠ 0 → M₀.count x = 0) :
    IsYanZhuTree (Multiset.replicate (T's.length + 1) r + Ms.sum + M₀)
      (.node 0 (.node r (T's.map (·.relabelRoot r)) :: T₀.children)) := by
  let M := Multiset.replicate (T's.length + 1) r + Ms.sum + M₀
  let grandcs := T's.map (·.relabelRoot r)
  let T := OrderedTree.node 0 (.node r grandcs :: T₀.children)
  rcases count_Ms_M₀_of_disj (M := M) rfl hr_Ms hr_M₀ hdisj_Ms hdisj_M₀ with ⟨hcnt_Ms, hcnt_M₀⟩
  have hgrand_labels : (grandcs.map OrderedTree.labels).sum =
      Multiset.replicate T's.length r + Ms.sum := by
    rw [sum_grandcs_labels_eq (r := r) (by simp [grandcs])]
    have hMs_eq : grandcs.map (fun g ↦ (g.relabelRoot 0).labels.erase 0) = Ms := by
      apply List.ext_getElem (by simp [grandcs, hlen]); intro i h₁ _
      have hTi := hT's i (by simpa [grandcs] using h₁)
      simp only [List.getElem_map, grandcs, OrderedTree.label_relabelRoot,
        OrderedTree.labels_relabelRoot, Multiset.erase_cons_head]
      rw [hTi.rootLabel_eq]; exact hTi.erase_zero_labels
    rw [hMs_eq]; simp [grandcs]
  have hlabels : T.labels = 0 ::ₘ M := by
    change (OrderedTree.node 0 (.node r grandcs :: T₀.children)).labels =
      0 ::ₘ (Multiset.replicate (T's.length + 1) r + Ms.sum + M₀)
    rw [OrderedTree.labels_node_listSum, List.map_cons, List.sum_cons,
      OrderedTree.labels_node_listSum, hgrand_labels, hT₀.sum_children_labels,
      Multiset.replicate_succ]; simp [add_assoc]
  have hM_cnt_r : M.count r = T's.length + 1 := by
    change (Multiset.replicate (T's.length + 1) r + Ms.sum + M₀).count r = _
    simp [listSum_count_eq_zero_iff.mpr hr_Ms, Multiset.count_eq_zero.mpr hr_M₀]
  refine ⟨hlabels, rfl, fun p hp hp_odd ↦ ?_⟩
  rcases p with _ | ⟨_ | m, q⟩
  · simp at hp_odd
  · rcases q with _ | ⟨i, q'⟩
    · change (T.subtreeAtPos [0]).children.length = M.count (T.labelAtPos [0]) - 1 ∧
        ∀ c ∈ (T.subtreeAtPos [0]).children, c.label = T.labelAtPos [0]
      have h0_lt : 0 < T.children.length := by simp [T]
      simp only [OrderedTree.subtreeAtPos_cons_of_lt T h0_lt, OrderedTree.subtreeAtPos_nil,
        OrderedTree.labelAtPos_cons_of_lt T h0_lt, OrderedTree.labelAtPos_nil, T,
        OrderedTree.children_node, List.getElem_cons_zero, OrderedTree.label_node, hM_cnt_r]
      simp [grandcs]
    · rcases (OrderedTree.cons_mem_positions_iff T 0 (i :: q')).mp hp with ⟨_, hiq⟩
      rcases (OrderedTree.cons_mem_positions_iff _ i q').mp hiq with ⟨hi_g, hq_g⟩
      simp only [T, OrderedTree.children_node, List.getElem_cons_zero] at hi_g hq_g
      have hi_T : i < T's.length := by simpa [grandcs] using hi_g
      have hq'_odd : Odd q'.length := by
        simp only [List.length_cons, Nat.odd_add_one, Nat.not_odd_iff_even,
          Nat.not_even_iff_odd] at hp_odd; exact hp_odd
      have hq'_pos : q' ∈ T's[i].positions := by simpa [grandcs] using hq_g
      rcases grandchild_subtree (r := r) (rest := T₀.children) hi_g hq_g hq'_odd 0 with
        ⟨_, _, hq'_ne, hsub0⟩
      have hrel0 : grandcs[i].relabelRoot 0 = T's[i] := by
        simp only [grandcs, List.getElem_map, OrderedTree.relabelRoot_relabelRoot]
        rw [← (hT's i hi_T).rootLabel_eq, OrderedTree.relabelRoot_label]
      rw [hrel0] at hsub0
      exact odd_cond_of_subtreeAt_eq (hT's i hi_T) hq'_pos hq'_odd hsub0
        (hcnt_Ms i (hlen ▸ hi_T) ((hT's i hi_T).labelAt_mem_of_ne_nil hq'_pos hq'_ne))
  · rcases (OrderedTree.cons_mem_positions_iff T (m + 1) q).mp hp with ⟨hm1, hq⟩
    have hm : m < T₀.children.length := by simpa [T] using hm1
    rcases sibling_subtree (.node r grandcs) T₀ hm (by simpa [T] using hq) with ⟨_, hp₀, hsub⟩
    exact odd_cond_of_subtreeAt_eq hT₀ hp₀ hp_odd hsub
      (hcnt_M₀ (hT₀.labelAt_mem_of_ne_nil hp₀ (by simp)))
end IsYanZhuTree

/-- **Root-leftmost-child recursive `iff` characterization** of `IsYanZhuTree` (`0 ∉ M`). -/
theorem isYanZhuTree_node_zero_cons_iff {M : Multiset ℕ} {r : ℕ}
    {grandcs rest : List (OrderedTree ℕ)} (hM : ∀ x ∈ M, 0 < x) :
    IsYanZhuTree M (.node 0 (.node r grandcs :: rest)) ↔
      r ∈ M ∧ grandcs.length = M.count r - 1 ∧ (∀ g ∈ grandcs, g.label = r) ∧
      (let Ms := grandcs.map fun g ↦ (g.relabelRoot 0).labels.erase 0
       let M₀ := (OrderedTree.node 0 rest).labels.erase 0
       M = Multiset.replicate (M.count r) r + Ms.sum + M₀ ∧ (∀ Mᵢ ∈ Ms, r ∉ Mᵢ) ∧ r ∉ M₀ ∧
       (∀ (i j : ℕ) (hi : i < Ms.length) (hj : j < Ms.length),
         i ≠ j → ∀ x, Ms[i].count x ≠ 0 → Ms[j].count x = 0) ∧
       (∀ Mᵢ ∈ Ms, ∀ x, Mᵢ.count x ≠ 0 → M₀.count x = 0) ∧
       (∀ (i : ℕ) (hi : i < grandcs.length),
         IsYanZhuTree ((grandcs[i].relabelRoot 0).labels.erase 0) (grandcs[i].relabelRoot 0)) ∧
       IsYanZhuTree M₀ (.node 0 rest)) := by
  let Ms := grandcs.map fun g ↦ (g.relabelRoot 0).labels.erase 0
  let M₀ := (OrderedTree.node 0 rest).labels.erase 0
  let T := OrderedTree.node 0 (.node r grandcs :: rest)
  constructor
  · intro hT
    have hp0 : [0] ∈ T.positions :=
      (OrderedTree.cons_mem_positions_iff T 0 []).mpr ⟨by simp [T], OrderedTree.nil_mem_positions _⟩
    have hsub0 : T.subtreeAtPos [0] = .node r grandcs := by
      rw [OrderedTree.subtreeAtPos_cons_of_lt T (by simp [T]), OrderedTree.subtreeAtPos_nil]; rfl
    have hlbl0 : T.labelAtPos [0] = r := by
      rw [OrderedTree.labelAtPos_def, hsub0]; rfl
    have hr_mem : r ∈ M := hlbl0 ▸ hT.labelAt_mem_of_ne_nil hp0 (by simp)
    have hgrand_len : grandcs.length = M.count r - 1 := by
      have h := hT.odd_children_length hp0 (by decide)
      rwa [show (OrderedTree.node 0 (.node r grandcs :: rest)).subtreeAtPos [0] = .node r grandcs
        from hsub0, show (OrderedTree.node 0 (.node r grandcs :: rest)).labelAtPos [0] = r
        from hlbl0] at h
    have hgrand_root : ∀ g ∈ grandcs, g.label = r := fun g hg ↦ by
      have hg' : g ∈ (T.subtreeAtPos [0]).children := by rwa [hsub0]
      have h := hT.odd_child_rootLabel hp0 (by decide) hg'
      rwa [show (OrderedTree.node 0 (.node r grandcs :: rest)).labelAtPos [0] = r from hlbl0] at h
    have hM₀_eq : M₀ = (rest.map OrderedTree.labels).sum := by simp [M₀]
    have hM_eq : M = Multiset.replicate (M.count r) r + Ms.sum + M₀ := by
      have hsum := hT.sum_children_labels
      simp only [OrderedTree.children_node, List.map_cons, List.sum_cons,
        OrderedTree.labels_node_listSum, IsYanZhuTree.sum_grandcs_labels_eq hgrand_root] at hsum
      have hrc : 1 ≤ M.count r := Multiset.count_pos.mpr hr_mem
      conv_lhs => rw [← hsum]
      rw [← hM₀_eq, ← Multiset.cons_add, ← Multiset.replicate_succ, hgrand_len,
        Nat.sub_add_cancel hrc, add_assoc]
    have hr_Ms_M₀ : (∀ Mᵢ ∈ Ms, r ∉ Mᵢ) ∧ r ∉ M₀ := by
      have hcnt := congrArg (Multiset.count r) hM_eq
      simp only [Multiset.count_add, Multiset.count_replicate_self] at hcnt
      exact ⟨IsYanZhuTree.listSum_count_eq_zero_iff.mp (by omega),
        Multiset.count_eq_zero.mp (by omega)⟩
    have hMs_wit : ∀ (j : ℕ) (hj : j < grandcs.length) {x : ℕ},
        x ∈ (grandcs[j].relabelRoot 0).labels.erase 0 →
        ∃ u : List ℕ, 0 :: j :: u ∈ T.positions ∧ T.labelAtPos (0 :: j :: u) = x := by
      intro j hj x hxj; rw [OrderedTree.erase_labels_relabelRoot] at hxj
      rcases (OrderedTree.mem_labels_iff_exists_mem_positions _ _).mp
        (Multiset.mem_of_mem_erase hxj) with ⟨u, hu, hlu⟩
      have h0_lt : 0 < T.children.length := by simp [T]
      have hj' : j < (T.children[0]).children.length := by simpa [T] using hj
      refine ⟨u, (OrderedTree.cons_mem_positions_iff T 0 (j :: u)).mpr
        ⟨h0_lt, (OrderedTree.cons_mem_positions_iff _ j u).mpr ⟨hj', hu⟩⟩, ?_⟩
      rw [OrderedTree.labelAtPos_cons_of_lt T h0_lt,
        OrderedTree.labelAtPos_cons_of_lt _ hj']; exact hlu
    have hdisj_both : ∀ (i : ℕ) (hi : i < Ms.length) (x : ℕ), Ms[i].count x ≠ 0 →
        (∀ (j : ℕ) (hj : j < Ms.length), i ≠ j → Ms[j].count x = 0) ∧ M₀.count x = 0 := by
      intro i hi x hxi; have hi_g : i < grandcs.length := by simpa [Ms] using hi
      have hxi' : x ∈ (grandcs[i].relabelRoot 0).labels.erase 0 := by
        simpa [Ms] using Multiset.count_ne_zero.mp hxi
      rcases hMs_wit i hi_g hxi' with ⟨u₁, hwu₁, hwlu₁⟩
      have hxM : x ∈ M := hwlu₁ ▸ hT.labelAt_mem_of_ne_nil hwu₁ (by simp)
      have hxr : x ≠ r := fun h ↦ hr_Ms_M₀.1 Ms[i] (List.getElem_mem hi)
        (h ▸ Multiset.count_ne_zero.mp hxi)
      rcases hT.existsUnique_odd_position hM hxM with ⟨p, ⟨hpm, hpo, hpl⟩, _⟩
      have hpref := fun {w} (hwm : w ∈ T.positions) (hwl : T.labelAtPos w = x) ↦
        hT.odd_position_prefix_of_labelAt_eq hM hpm hpo hwm (hwl.trans hpl.symm)
      rcases hpref hwu₁ hwlu₁ with ⟨_, hp⟩
      rcases p with _ | ⟨a, _ | ⟨b, p'⟩⟩
      · simp at hpo
      · injection hp with ha _; subst ha; exact absurd (hpl.symm.trans hlbl0) hxr
      · injection hp with ha htl; injection htl with hb _; subst ha hb
        refine ⟨fun j hj hij ↦ Multiset.count_eq_zero.mpr fun hxj ↦ ?_,
          Multiset.count_eq_zero.mpr fun hx0 ↦ ?_⟩
        · rcases hMs_wit j (by simpa [Ms] using hj) (by simpa [Ms] using hxj) with ⟨u₂, hwm, hwl⟩
          rcases hpref hwm hwl with ⟨_, hq⟩
          injection hq with _ hq'; injection hq' with hbij _; exact hij hbij
        · rw [hM₀_eq, mem_multiset_listSum] at hx0; rcases hx0 with ⟨L, hL, hxL⟩
          rcases List.mem_iff_getElem.mp hL with ⟨m, hm, hLm⟩
          simp only [List.length_map] at hm; simp only [List.getElem_map] at hLm
          rcases (OrderedTree.mem_labels_iff_exists_mem_positions _ _).mp
            (hLm ▸ hxL) with ⟨u, hu, hl⟩
          have hm' : m + 1 < T.children.length := by simp [T]; omega
          have hwm := (OrderedTree.cons_mem_positions_iff T (m + 1) u).mpr ⟨hm', hu⟩
          rcases hpref hwm ((OrderedTree.labelAtPos_cons_of_lt T hm' u).trans hl) with ⟨_, hq⟩
          exact nomatch hq
    have hdisj_Ms : ∀ (i j : ℕ) (hi : i < Ms.length) (hj : j < Ms.length),
        i ≠ j → ∀ x, Ms[i].count x ≠ 0 → Ms[j].count x = 0 :=
      fun i j hi hj hij x hxi ↦ (hdisj_both i hi x hxi).1 j hj hij
    have hdisj_M₀ : ∀ Mᵢ ∈ Ms, ∀ x, Mᵢ.count x ≠ 0 → M₀.count x = 0 := fun Mᵢ hMᵢ x hxi ↦ by
      rcases List.mem_iff_getElem.mp hMᵢ with ⟨i, hi, rfl⟩; exact (hdisj_both i hi x hxi).2
    rcases IsYanZhuTree.count_Ms_M₀_of_disj hM_eq hr_Ms_M₀.1 hr_Ms_M₀.2 hdisj_Ms hdisj_M₀ with
      ⟨hcnt_Ms, hcnt_M₀⟩
    have hTi : ∀ (i : ℕ) (hi : i < grandcs.length),
        IsYanZhuTree ((grandcs[i].relabelRoot 0).labels.erase 0) (grandcs[i].relabelRoot 0) := by
      intro i hi; let T' := grandcs[i].relabelRoot 0
      refine ⟨(Multiset.cons_erase (by simpa [T'] using OrderedTree.label_mem_labels T')).symm,
        OrderedTree.label_relabelRoot 0 _, fun q hq hq_odd ↦ ?_⟩
      rcases IsYanZhuTree.grandchild_subtree (r := r) (rest := rest) hi
        (by simpa [T'] using hq) hq_odd 0 with ⟨hp_T, ho_T, hq_ne, hsub⟩
      refine IsYanZhuTree.odd_cond_of_subtreeAt_eq hT hp_T ho_T hsub.symm ?_
      rw [show T.labelAtPos (0 :: i :: q) = T'.labelAtPos q by
        rw [OrderedTree.labelAtPos_def, OrderedTree.labelAtPos_def, hsub]]
      have hi_Ms : i < Ms.length := by simpa [Ms] using hi
      have hxi : T'.labelAtPos q ∈ Ms[i] := by
        simpa [Ms, T'] using OrderedTree.labelAtPos_mem_erase_label_of_ne_nil hq hq_ne
      simpa [Ms, T'] using (hcnt_Ms i hi_Ms hxi).symm
    have hT₀ : IsYanZhuTree M₀ (.node 0 rest) := by
      let T₀ := OrderedTree.node 0 rest
      refine ⟨(Multiset.cons_erase (by simp)).symm, rfl, fun p₀ hp₀ hp₀_odd ↦ ?_⟩
      rcases p₀ with _ | ⟨m, q⟩
      · simp at hp₀_odd
      · rcases (OrderedTree.cons_mem_positions_iff T₀ m q).mp hp₀ with ⟨hm, hq⟩
        rcases IsYanZhuTree.sibling_subtree (.node r grandcs) T₀ hm hq with ⟨hp_T, _, hsub⟩
        refine IsYanZhuTree.odd_cond_of_subtreeAt_eq hT hp_T hp₀_odd hsub.symm ?_
        rw [show T.labelAtPos ((m + 1) :: q) = T₀.labelAtPos (m :: q) from
          (OrderedTree.labelAtPos_def T _).trans
            ((congrArg OrderedTree.label hsub).trans (OrderedTree.labelAtPos_def T₀ _).symm)]
        have hx0 : T₀.labelAtPos (m :: q) ∈ M₀ := by
          simpa [M₀, T₀] using OrderedTree.labelAtPos_mem_erase_label_of_ne_nil hp₀ (by simp)
        exact (hcnt_M₀ hx0).symm
    exact ⟨hr_mem, hgrand_len, hgrand_root, hM_eq, hr_Ms_M₀.1, hr_Ms_M₀.2,
      hdisj_Ms, hdisj_M₀, hTi, hT₀⟩
  · rintro ⟨hr_mem, hlen, hg_root, hM_eq, hr_Ms, hr_M₀, hdisj_Ms, hdisj_M₀, hTi, hT₀⟩
    let T's := grandcs.map (·.relabelRoot 0)
    have hgrand_eq : T's.map (·.relabelRoot r) = grandcs := by
      dsimp [T's]; rw [List.map_map, List.map_congr_left fun g hg ↦ ?_, List.map_id]
      simp only [Function.comp_apply, OrderedTree.relabelRoot_relabelRoot, id_eq]
      rw [← hg_root g hg, OrderedTree.relabelRoot_label]
    have hrep_len : T's.length + 1 = M.count r := by
      have := Multiset.count_pos.mpr hr_mem; simp [T's, hlen]; omega
    have hmk := IsYanZhuTree.mk_cons (r := r) (Ms := Ms) (T's := T's)
      (M₀ := M₀) (T₀ := .node 0 rest) (by simp [Ms, T's])
      (fun i hi ↦ by simpa [Ms, T's] using hTi i (by simpa [T's] using hi))
      hT₀ hr_Ms hr_M₀ hdisj_Ms hdisj_M₀
    rw [hgrand_eq, hrep_len, ← hM_eq] at hmk; exact hmk

/-- Forward decomposition of `IsYanZhuTree M (node 0 (node r grandcs :: rest))` (`0 ∉ M`). -/
theorem IsYanZhuTree.decompose_cons {M : Multiset ℕ} {r : ℕ}
    {grandcs rest : List (OrderedTree ℕ)} (hM : ∀ x ∈ M, 0 < x)
    (hT : IsYanZhuTree M (.node 0 (.node r grandcs :: rest))) :
    let Ms : List (Multiset ℕ) := grandcs.map fun g ↦ (g.relabelRoot 0).labels.erase 0
    let M₀ : Multiset ℕ := (OrderedTree.node 0 rest).labels.erase 0
    r ∈ M ∧ grandcs.length = M.count r - 1 ∧ (∀ g ∈ grandcs, g.label = r) ∧
    M = Multiset.replicate (M.count r) r + Ms.sum + M₀ ∧ (∀ Mᵢ ∈ Ms, r ∉ Mᵢ) ∧ r ∉ M₀ ∧
    (∀ x ∈ M, x ≠ r →
      (M₀.count x = M.count x ∧ ∀ Mᵢ ∈ Ms, Mᵢ.count x = 0) ∨
      ∃ (i : ℕ) (hi : i < Ms.length), Ms[i].count x = M.count x ∧
        (∀ (j : ℕ) (hj : j < Ms.length), j ≠ i → Ms[j].count x = 0) ∧ M₀.count x = 0) ∧
    (∀ (i : ℕ) (hi : i < grandcs.length),
      IsYanZhuTree ((grandcs[i].relabelRoot 0).labels.erase 0) (grandcs[i].relabelRoot 0)) ∧
    IsYanZhuTree M₀ (.node 0 rest) := by
  dsimp only
  let Ms : List (Multiset ℕ) := grandcs.map fun g ↦ (g.relabelRoot 0).labels.erase 0
  let M₀ : Multiset ℕ := (OrderedTree.node 0 rest).labels.erase 0
  rcases (isYanZhuTree_node_zero_cons_iff hM).mp hT with
    ⟨hr_mem, hlen, hg_root, hM_eq, hr_Ms, hr_M₀, hdisj_Ms, hdisj_M₀, hTi, hT₀⟩
  have hM_eq' : M = Multiset.replicate (M.count r) r + Ms.sum + M₀ := hM_eq
  rcases count_Ms_M₀_of_disj hM_eq' hr_Ms hr_M₀ hdisj_Ms hdisj_M₀ with ⟨hcnt_Ms, hcnt_M₀⟩
  refine ⟨hr_mem, hlen, hg_root, hM_eq', hr_Ms, hr_M₀, fun x hx hxr ↦ ?_, hTi, hT₀⟩
  by_cases hx0 : M₀.count x = 0
  · right
    have hx_sum : x ∈ Ms.sum := by
      rw [hM_eq'] at hx
      rcases Multiset.mem_add.mp hx with h1 | hxM₀
      · exact (Multiset.mem_add.mp h1).elim
          (fun hrep ↦ absurd (Multiset.eq_of_mem_replicate hrep) hxr) id
      · exact absurd hxM₀ (Multiset.count_eq_zero.mp hx0)
    rcases mem_multiset_listSum.mp hx_sum with ⟨Mᵢ, hMᵢ, hxMᵢ⟩
    rcases List.mem_iff_getElem.mp hMᵢ with ⟨i, hi, rfl⟩
    exact ⟨i, hi, (hcnt_Ms i hi hxMᵢ).symm,
      fun j hj hji ↦ hdisj_Ms i j hi hj hji.symm x (Multiset.count_ne_zero.mpr hxMᵢ), hx0⟩
  · left
    exact ⟨(hcnt_M₀ (Multiset.count_ne_zero.mp hx0)).symm, fun Mᵢ hMᵢ ↦ by
      by_contra hnz; exact hx0 (hdisj_M₀ Mᵢ hMᵢ x hnz)⟩

/-! ### Unconditional Finiteness (`Fintype`) of `YanZhuTree M` -/

/-- Finite sets of bounded-length lists (`listsMaxLen`) and bounded-size trees (`treesMaxVerts`). -/
def listsMaxLen {β : Type*} [DecidableEq β] (U : Finset β) : ℕ → Finset (List β)
  | 0 => {[]} | k + 1 => insert [] (U.biUnion fun x ↦ (listsMaxLen U k).image (x :: ·))
private theorem mem_listsMaxLen {β : Type*} [DecidableEq β] {U : Finset β} :
    ∀ {k : ℕ} {xs : List β}, xs.length ≤ k → (∀ x ∈ xs, x ∈ U) → xs ∈ listsMaxLen U k
  | 0, [], _, _ | k + 1, [], _, _ => by simp [listsMaxLen]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | k + 1, x :: xs, hlen, hmem => by
    simp only [listsMaxLen, Finset.mem_insert, reduceCtorEq, Finset.mem_biUnion, Finset.mem_image,
      false_or]
    exact ⟨x, hmem x (List.mem_cons_self ..), xs,
      mem_listsMaxLen (by simp at hlen; omega) (fun y hy ↦ hmem y (List.mem_cons_of_mem x hy)),
      rfl⟩
/-- Finite set of ordered trees with labels in `S` and at most `n` vertices. -/
def treesMaxVerts {α : Type*} [DecidableEq α] (S : Finset α) : ℕ → Finset (OrderedTree α)
  | 0 => ∅ | n + 1 => S.biUnion fun lbl ↦ (listsMaxLen (treesMaxVerts S n) n).image (.node lbl ·)
private theorem mem_treesMaxVerts {α : Type*} [DecidableEq α] {S : Finset α} :
    ∀ {n : ℕ} {T : OrderedTree α},
      T.nodeCount ≤ n → (∀ x ∈ T.labels, x ∈ S) → T ∈ treesMaxVerts S n
  | 0, T, hle, _ => absurd hle (by have := T.one_le_nodeCount; omega)
  | n + 1, .node lbl cs, hle, hmem => by
    simp only [OrderedTree.nodeCount_node] at hle
    simp only [treesMaxVerts, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨lbl, hmem lbl (by simp), cs, mem_listsMaxLen ?_ ?_, rfl⟩
    · have hcs_len : ∀ xs : List (OrderedTree α),
          xs.length ≤ (xs.map OrderedTree.nodeCount).sum := fun xs ↦ by
        induction xs with
        | nil => simp
        | cons c cs' ih =>
          have := c.one_le_nodeCount; simp only [List.length_cons, List.map_cons, List.sum_cons]
          omega
      have := hcs_len cs; omega
    · intro c hc
      have := nat_le_sum_of_mem (List.mem_map_of_mem (f := OrderedTree.nodeCount) hc)
      refine mem_treesMaxVerts (by omega) fun x hx ↦ hmem x ?_
      rw [OrderedTree.labels_node_listSum, Multiset.mem_cons]
      exact Or.inr (mem_multiset_listSum.mpr ⟨c.labels, List.mem_map_of_mem hc, hx⟩)
instance instFintypeYanZhuTree (M : Multiset ℕ) : Fintype (YanZhuTree M) :=
  Fintype.subtype ((treesMaxVerts (0 ::ₘ M).toFinset (M.card + 1)).filter (IsYanZhuTree M))
    fun T ↦ by
      simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro hT
      refine mem_treesMaxVerts (by rw [hT.numVertices_eq]) fun x hx ↦ ?_
      rw [Multiset.mem_toFinset, ← hT.labels_eq]; exact hx

end Papers.arxiv_2106_04348
