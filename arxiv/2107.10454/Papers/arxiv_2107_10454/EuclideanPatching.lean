module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.EuclideanGeometry
public import Mathlib.Data.Fin.Tuple.Sort

import CslibFrontier.Algorithms.Lean.Euler.Circuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 1D Eulerian Arora Segment Patching Lemma (`main.tex:507-510`)

This module proves the 1D Arora segment-patching lemma (`arora_segment_patch`) via
`Cslib.Algorithms.Lean.Euler.eulerCircuit`: given `c ≥ 1` crossings along an interval `[lo, hi]`
with incoming sides `sideIn : Fin c → Bool`, subdividing each piece with a unique midpoint vertex
`PatchV.mid j` produces an Eulerian multigraph whose circuit decodes into a chaining sequence of
`PatchStep c` traversing every piece exactly once (forward/reversed), crossing between the two
sides exactly `2` times at `Tuple.sort y 0` (when `c` is even) or `1` time at `Tuple.sort y (c - 1)`
(when `c` is odd), and adding total same-side bridge length at most `6 * (hi - lo)`.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators
open Cslib.Algorithms.Lean.Euler

/-! ### 1D Eulerian Arora Patching (`arora_segment_patch`) -/

section AroraPatching

/-- Vertex type for the 1D Eulerian Arora patching multigraph with `c` crossings:
`out` is the virtual outer endpoint, `side b i` is the `b`-side copy of crossing `i`, and
`mid j` is the unique midpoint separating piece `j` from all bridge and crossing edges. -/
inductive PatchV (c : ℕ)
  | out : PatchV c
  | side (b : Bool) (i : Fin c) : PatchV c
  | mid (j : Fin (c + 1)) : PatchV c
  deriving DecidableEq

/-- A single step in the patched walk returned by `arora_segment_patch`. -/
inductive PatchStep (c : ℕ)
  | piece (j : Fin (c + 1)) (rev : Bool) : PatchStep c
  | sameSide (b : Bool) (i₁ i₂ : Fin c) : PatchStep c
  | cross (i : Fin c) (fromSide : Bool) : PatchStep c
  deriving DecidableEq

/-- Start vertex (`PatchV c`) of a `PatchStep`. -/
@[expose] def PatchStep.src {c : ℕ} (sideIn : Fin c → Bool) : PatchStep c → PatchV c
  | .piece j false =>
    if h : j.val = 0 then PatchV.out
    else PatchV.side (!sideIn ⟨j.val - 1, by omega⟩) ⟨j.val - 1, by omega⟩
  | .piece j true =>
    if h : j.val = c then PatchV.out
    else PatchV.side (sideIn ⟨j.val, by omega⟩) ⟨j.val, by omega⟩
  | .sameSide b i₁ _ => PatchV.side b i₁
  | .cross i b => PatchV.side b i

/-- End vertex (`PatchV c`) of a `PatchStep`. -/
@[expose] def PatchStep.dst {c : ℕ} (sideIn : Fin c → Bool) : PatchStep c → PatchV c
  | .piece j false =>
    if h : j.val = c then PatchV.out
    else PatchV.side (sideIn ⟨j.val, by omega⟩) ⟨j.val, by omega⟩
  | .piece j true =>
    if h : j.val = 0 then PatchV.out
    else PatchV.side (!sideIn ⟨j.val - 1, by omega⟩) ⟨j.val - 1, by omega⟩
  | .sameSide b _ i₂ => PatchV.side b i₂
  | .cross i b => PatchV.side (!b) i

theorem PatchStep.src_piece_false {c : ℕ} (sideIn : Fin c → Bool) (j : Fin (c + 1)) :
    PatchStep.src sideIn (.piece j false) =
      if h : j.val = 0 then PatchV.out
      else PatchV.side (!sideIn ⟨j.val - 1, by omega⟩) ⟨j.val - 1, by omega⟩ := rfl

theorem PatchStep.src_piece_true {c : ℕ} (sideIn : Fin c → Bool) (j : Fin (c + 1)) :
    PatchStep.src sideIn (.piece j true) =
      if h : j.val = c then PatchV.out
      else PatchV.side (sideIn ⟨j.val, by omega⟩) ⟨j.val, by omega⟩ := rfl

theorem PatchStep.src_sameSide {c : ℕ} (sideIn : Fin c → Bool) (b : Bool) (i₁ i₂ : Fin c) :
    PatchStep.src sideIn (.sameSide b i₁ i₂) = PatchV.side b i₁ := rfl

theorem PatchStep.src_cross {c : ℕ} (sideIn : Fin c → Bool) (i : Fin c) (b : Bool) :
    PatchStep.src sideIn (.cross i b) = PatchV.side b i := rfl

theorem PatchStep.dst_piece_false {c : ℕ} (sideIn : Fin c → Bool) (j : Fin (c + 1)) :
    PatchStep.dst sideIn (.piece j false) =
      if h : j.val = c then PatchV.out
      else PatchV.side (sideIn ⟨j.val, by omega⟩) ⟨j.val, by omega⟩ := rfl

theorem PatchStep.dst_piece_true {c : ℕ} (sideIn : Fin c → Bool) (j : Fin (c + 1)) :
    PatchStep.dst sideIn (.piece j true) =
      if h : j.val = 0 then PatchV.out
      else PatchV.side (!sideIn ⟨j.val - 1, by omega⟩) ⟨j.val - 1, by omega⟩ := rfl

theorem PatchStep.dst_sameSide {c : ℕ} (sideIn : Fin c → Bool) (b : Bool) (i₁ i₂ : Fin c) :
    PatchStep.dst sideIn (.sameSide b i₁ i₂) = PatchV.side b i₂ := rfl

theorem PatchStep.dst_cross {c : ℕ} (sideIn : Fin c → Bool) (i : Fin c) (b : Bool) :
    PatchStep.dst sideIn (.cross i b) = PatchV.side (!b) i := rfl

/-- Helper: decode an Euler circuit `C : List (PatchV c)` into a list of `PatchStep c`. -/
private def decodePatchSteps {c : ℕ} (sideIn : Fin c → Bool) : List (PatchV c) → List (PatchStep c)
  | [] => []
  | [_] => []
  | [_, _] => []
  | PatchV.side b₁ i₁ :: PatchV.side b₂ i₂ :: tl =>
    (if b₁ = b₂ then .sameSide b₁ i₁ i₂ else .cross i₁ b₁) ::
      decodePatchSteps sideIn (PatchV.side b₂ i₂ :: tl)
  | u :: PatchV.mid j :: v :: tl =>
    let rev : Bool := decide (u ≠ PatchStep.src sideIn (.piece j false))
    .piece j rev :: decodePatchSteps sideIn (v :: tl)
  | _ :: tl => decodePatchSteps sideIn tl

/-- Symmetric edge cost on `PatchV c` measuring ONLY same-side bridge lengths `|y i₁ - y i₂|`. -/
private def patchBridgeCost {c : ℕ} (y : Fin c → ℝ) : PatchV c → PatchV c → ℝ
  | PatchV.side b₁ i₁, PatchV.side b₂ i₂ => if b₁ = b₂ then |y i₁ - y i₂| else 0
  | _, _ => 0

private theorem patchBridgeCost_symm {c : ℕ} (y : Fin c → ℝ) (u v : PatchV c) :
    patchBridgeCost y u v = patchBridgeCost y v u := by
  cases u <;> cases v <;> simp [patchBridgeCost, eq_comm, abs_sub_comm]

/-- Symmetric edge indicator on `PatchV c` counting ONLY crossing edges. -/
private def patchCrossCost {c : ℕ} : PatchV c → PatchV c → ℝ
  | PatchV.side b₁ _, PatchV.side b₂ _ => if b₁ ≠ b₂ then 1 else 0
  | _, _ => 0

private theorem patchCrossCost_symm {c : ℕ} (u v : PatchV c) :
    patchCrossCost u v = patchCrossCost v u := by
  cases u <;> cases v <;> simp [patchCrossCost, ne_comm]

private theorem degree_cons_aux {α : Type*} [DecidableEq α] (e : α × α) (L : List (α × α))
    (x : α) :
    degree (e :: L) x = (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0) + degree L x := by
  simp only [degree, List.map_cons, List.sum_cons, ends]
  by_cases h1 : e.1 = x <;> by_cases h2 : e.2 = x <;> simp [h1, h2, Ne.symm]

private theorem degree_consecutivePairs_formula {α : Type*} [DecidableEq α]
    (l : List α) (x : α) :
    degree l.consecutivePairs x + (if l.head? = some x then 1 else 0) +
      (if l.getLast? = some x then 1 else 0) =
    2 * (l.filter fun y ↦ y = x).length := by
  induction l with
  | nil => simp [List.consecutivePairs, degree]
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.consecutivePairs, degree, List.head?_cons,
        List.getLast?_singleton, List.filter_cons, List.filter_nil, Option.some.injEq]
      by_cases hax : a = x <;> simp [hax]
    | cons b tl' =>
      rw [List.consecutivePairs_cons_cons, degree_cons_aux, List.head?_cons,
        List.getLast?_cons_cons, List.filter_cons]
      simp only [List.head?_cons, Option.some.injEq] at ih ⊢
      by_cases hax : a = x <;> by_cases hbx : b = x <;> simp [hax, hbx] at ih ⊢ <;> omega

private theorem perm_reverse_consecutivePairs {α : Type*} (l : List α) :
    (l.reverse.consecutivePairs.map undirected).Perm (l.consecutivePairs.map undirected) := by
  induction l with
  | nil => simp [List.consecutivePairs]
  | cons a tl ih =>
    cases tl with
    | nil => simp [List.consecutivePairs]
    | cons b tl' =>
      simp only [List.reverse_cons, List.consecutivePairs_cons_cons, List.map_cons]
      have h1 : (tl'.reverse ++ [b] ++ [a]).consecutivePairs =
          (tl'.reverse ++ [b]).consecutivePairs ++ [(b, a)] := by
        rw [List.append_assoc, show [b] ++ [a] = b :: [a] from rfl, consecutivePairs_append_cons]
        simp [List.consecutivePairs]
      rw [h1, List.map_append, List.map_singleton, show undirected (b, a) = undirected (a, b) from
        Sym2.eq_swap, ← List.reverse_cons]
      exact (List.perm_append_singleton _ _).trans (List.Perm.cons _ ih)

private theorem getElem_zero_one_mem_consecutivePairs {α : Type*} (l : List α) (h : 2 ≤ l.length) :
    (l[0]'(by omega), l[1]'(by omega)) ∈ l.consecutivePairs := by
  rcases l with _ | ⟨a, _ | ⟨b, tl'⟩⟩ <;> simp [List.consecutivePairs] at h ⊢

private theorem filter_finRange_singleton {n : ℕ} (a : Fin n) (p : Fin n → Bool)
    (hp : ∀ x : Fin n, p x = true ↔ x = a) : (List.finRange n).filter p = [a] :=
  List.perm_singleton.mp ((List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter p)
    (List.nodup_singleton a)).mpr fun x ↦ by simp [hp])

private theorem getElem_pair_mem_consecutivePairs {α : Type*} :
    ∀ (l : List α) (i : ℕ) (hi : i + 1 < l.length),
      (l[i]'(by omega), l[i + 1]'hi) ∈ l.consecutivePairs
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | a :: b :: tl, 0, _ => by simp [List.consecutivePairs]
  | a :: b :: tl, i + 1, hi => by
    rw [List.consecutivePairs_cons_cons]
    exact List.mem_cons_of_mem _ (getElem_pair_mem_consecutivePairs (b :: tl) i (by simpa using hi))

private theorem two_le_filter_of_distinct_indices {α : Type*} [DecidableEq α]
    (l : List α) (a : α) {i j : ℕ} (hij : i < j) (hj : j < l.length)
    (hi : l[i]'(by omega) = a) (hj_eq : l[j]'hj = a) :
    2 ≤ (l.filter fun x ↦ decide (x = a)).length := by
  rw [(List.take_append_drop (i + 1) l).symm, List.filter_append, List.length_append]
  have hm1 : a ∈ (l.take (i + 1)).filter (fun x ↦ decide (x = a)) := List.mem_filter.mpr
    ⟨(by rw [List.getElem_take]; exact hi : (l.take (i + 1))[i]'(by simp; omega) = a) ▸
      List.getElem_mem _, by simp⟩
  have hm2 : a ∈ (l.drop (i + 1)).filter (fun x ↦ decide (x = a)) := List.mem_filter.mpr
    ⟨(by rw [List.getElem_drop]; simpa [show i + 1 + (j - (i + 1)) = j by omega] using hj_eq :
        (l.drop (i + 1))[j - (i + 1)]'(by simp; omega) = a) ▸ List.getElem_mem _, by simp⟩
  have := List.length_pos_of_mem hm1; have := List.length_pos_of_mem hm2; omega

private theorem not_mem_interior_of_filter_eq_two {α : Type*} [DecidableEq α]
    (l : List α) (a : α) (hlen : 3 ≤ l.length)
    (h0 : l[0]'(by omega) = a) (hlast : l[l.length - 1]'(by omega) = a)
    (hcnt : (l.filter fun x ↦ decide (x = a)).length = 2)
    (i : ℕ) (hi1 : 0 < i) (hi2 : i + 1 < l.length) : l[i]'(by omega) ≠ a := by
  intro heq
  have h1 : a ∈ (l.take 1).filter (fun x ↦ decide (x = a)) := List.mem_filter.mpr
    ⟨(by rw [List.getElem_take]; exact h0 : (l.take 1)[0]'(by simp; omega) = a) ▸
      List.getElem_mem _, by simp⟩
  have h2 : 2 ≤ ((l.drop 1).filter fun x ↦ decide (x = a)).length :=
    two_le_filter_of_distinct_indices (l.drop 1) a (i := i - 1) (j := l.length - 2) (by omega)
      (by simp; omega) (by rw [List.getElem_drop]; simpa [show 1 + (i - 1) = i by omega] using heq)
      (by rw [List.getElem_drop]
          simpa [show 1 + (l.length - 2) = l.length - 1 by omega] using hlast)
  rw [(List.take_append_drop 1 l).symm, List.filter_append, List.length_append] at hcnt
  have := List.length_pos_of_mem h1; omega

private theorem count_undirected_ge_two_of_return {α : Type*} [DecidableEq α]
    (l : List α) (i : ℕ) (hi : i + 2 < l.length) (heq : l[i]'(by omega) = l[i + 2]'hi) :
    2 ≤ (l.consecutivePairs.map undirected).count
      (undirected (l[i]'(by omega), l[i + 1]'(by omega))) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    rcases tl with _ | ⟨b, _ | ⟨c, rest⟩⟩
    · simp at hi
    · simp at hi
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq ⊢
        rw [List.consecutivePairs_cons_cons, List.consecutivePairs_cons_cons, List.map_cons,
          List.map_cons, List.count_cons, List.count_cons]
        have h2 : undirected (b, c) = undirected (a, b) := by rw [← heq]; exact Sym2.eq_swap
        simp [h2]
      | succ i' =>
        simp only [List.getElem_cons_succ] at heq ⊢
        rw [List.consecutivePairs_cons_cons, List.map_cons, List.count_cons]
        have hih := ih i' (by simpa using hi) heq
        simp only [List.getElem_cons_succ] at hih; omega

private theorem telescope_sum_fin {c : ℕ} (hc : 0 < c) (f : Fin c → ℝ) :
    ∀ (m : ℕ) (hm : m < c),
      ∑ t : Fin m, (f ⟨t.val + 1, by omega⟩ - f ⟨t.val, by omega⟩) = f ⟨m, hm⟩ - f ⟨0, hc⟩ := by
  intro m; induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm; rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; rw [ih (by omega)]; ring

/-! #### Modular Multigraph Construction and Properties -/

private def patchU {c : ℕ} (sideIn : Fin c → Bool) (j : Fin (c + 1)) : PatchV c :=
  PatchStep.src sideIn (.piece j false)

private def patchV {c : ℕ} (sideIn : Fin c → Bool) (j : Fin (c + 1)) : PatchV c :=
  PatchStep.dst sideIn (.piece j false)

private def patchPieceEdges {c : ℕ} (sideIn : Fin c → Bool) : List (PatchV c × PatchV c) :=
  (List.finRange (c + 1)).flatMap fun j ↦
    [(patchU sideIn j, PatchV.mid j), (PatchV.mid j, patchV sideIn j)]

private def patchSpanHalf {c : ℕ} (π : Equiv.Perm (Fin c)) (b : Bool) :
    List (PatchV c × PatchV c) :=
  (List.finRange (c - 1)).map fun t ↦
    (PatchV.side b (π ⟨t.val, by omega⟩), PatchV.side b (π ⟨t.val + 1, by omega⟩))

private def patchSpanEdges {c : ℕ} (π : Equiv.Perm (Fin c)) : List (PatchV c × PatchV c) :=
  patchSpanHalf π false ++ patchSpanHalf π false ++ patchSpanHalf π true ++ patchSpanHalf π true

private def patchMatchHalf {c : ℕ} (π : Equiv.Perm (Fin c)) (b : Bool) :
    List (PatchV c × PatchV c) :=
  (List.finRange (c / 2)).map fun t ↦
    (PatchV.side b (π ⟨2 * t.val, by omega⟩), PatchV.side b (π ⟨2 * t.val + 1, by omega⟩))

private def patchMatchEdges {c : ℕ} (π : Equiv.Perm (Fin c)) : List (PatchV c × PatchV c) :=
  patchMatchHalf π false ++ patchMatchHalf π true

private def patchCrossIdx {c : ℕ} (hc : 0 < c) (π : Equiv.Perm (Fin c)) : Fin c :=
  if c % 2 = 0 then π ⟨0, hc⟩ else π ⟨c - 1, by omega⟩

private def patchCrossEdges {c : ℕ} (hc : 0 < c) (π : Equiv.Perm (Fin c)) :
    List (PatchV c × PatchV c) :=
  if c % 2 = 0 then
    [(PatchV.side false (π ⟨0, hc⟩), PatchV.side true (π ⟨0, hc⟩)),
     (PatchV.side false (π ⟨0, hc⟩), PatchV.side true (π ⟨0, hc⟩))]
  else
    [(PatchV.side false (π ⟨c - 1, by omega⟩), PatchV.side true (π ⟨c - 1, by omega⟩))]

private def patchH {c : ℕ} (hc : 0 < c) (sideIn : Fin c → Bool) (π : Equiv.Perm (Fin c)) :
    List (PatchV c × PatchV c) :=
  patchPieceEdges sideIn ++ patchSpanEdges π ++ patchMatchEdges π ++ patchCrossEdges hc π

private theorem patchH_split {c : ℕ} (hc : 0 < c) (sideIn : Fin c → Bool) (π : Equiv.Perm (Fin c)) :
    patchH hc sideIn π =
      patchPieceEdges sideIn ++
        (patchSpanEdges π ++ patchMatchEdges π ++ patchCrossEdges hc π) := by
  simp [patchH, List.append_assoc]

private theorem patchOther_sides {c : ℕ} (hc : 0 < c) (π : Equiv.Perm (Fin c))
    (e : PatchV c × PatchV c)
    (he : e ∈ patchSpanEdges π ++ patchMatchEdges π ++ patchCrossEdges hc π) :
    (∃ b₁ i₁, e.1 = PatchV.side b₁ i₁) ∧ (∃ b₂ i₂, e.2 = PatchV.side b₂ i₂) := by
  have h1 : e ∈ patchSpanEdges π ∨ e ∈ patchMatchEdges π ∨ e ∈ patchCrossEdges hc π := by
    simpa [List.mem_append, or_assoc] using he
  rcases h1 with hs | hm | hcr
  · simp only [patchSpanEdges, patchSpanHalf, List.mem_append, List.mem_map] at hs
    rcases hs with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
      exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  · simp only [patchMatchEdges, patchMatchHalf, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  · dsimp only [patchCrossEdges] at hcr
    split_ifs at hcr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hcr
    · rcases hcr with rfl | rfl <;> exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
    · subst hcr; exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

private theorem patchDeg_piece_out {c : ℕ} (hc : 0 < c) (sideIn : Fin c → Bool) :
    degree (patchPieceEdges sideIn) PatchV.out = 2 := by
  have hgen : ∀ l : List (Fin (c + 1)),
      degree (l.flatMap fun j ↦ [(patchU sideIn j, PatchV.mid j),
        (PatchV.mid j, patchV sideIn j)]) PatchV.out =
        (l.filter fun j ↦ decide (j.val = 0)).length +
          (l.filter fun j ↦ decide (j.val = c)).length := by
    intro l; induction l with
    | nil => simp [degree]
    | cons j tl ih =>
      rw [List.flatMap_cons, degree_append, ih, List.filter_cons, List.filter_cons]
      have hu : patchU sideIn j = PatchV.out ↔ j.val = 0 := by
        dsimp only [patchU, PatchStep.src]; split_ifs with h <;> simp [h]
      have hv : patchV sideIn j = PatchV.out ↔ j.val = c := by
        dsimp only [patchV, PatchStep.dst]; split_ifs with h <;> simp [h]
      have h1 : degree [(patchU sideIn j, PatchV.mid j),
          (PatchV.mid j, patchV sideIn j)] PatchV.out =
          (if j.val = 0 then 1 else 0) + (if j.val = c then 1 else 0) := by
        rw [degree_cons_aux, degree_cons_aux]; simp [degree, hu, hv]
      rw [h1]
      by_cases h0 : j.val = 0
      · have hnc : j.val ≠ c := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, ite_eq_right_iff.mpr fun h ↦ absurd h hnc,
          decide_eq_true h0, decide_eq_false hnc]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
      · by_cases hcc : j.val = c
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ite_eq_left_iff.mpr fun h ↦ absurd hcc h,
            decide_eq_false h0, decide_eq_true hcc]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ite_eq_right_iff.mpr fun h ↦ absurd h hcc,
            decide_eq_false h0, decide_eq_false hcc]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
  dsimp only [patchPieceEdges]
  rw [hgen,
    filter_finRange_singleton ⟨0, Nat.succ_pos c⟩ _ (fun x ↦ by
      rw [decide_eq_true_eq, Fin.ext_iff]),
    filter_finRange_singleton ⟨c, Nat.lt_succ_self c⟩ _ (fun x ↦ by
      rw [decide_eq_true_eq, Fin.ext_iff])]
  simp

private theorem patchDeg_piece_mid {c : ℕ} (sideIn : Fin c → Bool) (j₀ : Fin (c + 1)) :
    degree (patchPieceEdges sideIn) (PatchV.mid j₀) = 2 := by
  have hgen : ∀ l : List (Fin (c + 1)),
      degree (l.flatMap fun j ↦ [(patchU sideIn j, PatchV.mid j),
        (PatchV.mid j, patchV sideIn j)]) (PatchV.mid j₀) =
        2 * (l.filter fun j ↦ decide (j = j₀)).length := by
    intro l; induction l with
    | nil => simp [degree]
    | cons j tl ih =>
      rw [List.flatMap_cons, degree_append, ih, List.filter_cons]
      have hu : patchU sideIn j ≠ PatchV.mid j₀ := by
        dsimp only [patchU, PatchStep.src]; split_ifs <;> simp
      have hv : patchV sideIn j ≠ PatchV.mid j₀ := by
        dsimp only [patchV, PatchStep.dst]; split_ifs <;> simp
      have h1 : degree [(patchU sideIn j, PatchV.mid j),
          (PatchV.mid j, patchV sideIn j)] (PatchV.mid j₀) =
          if j = j₀ then 2 else 0 := by
        rw [degree_cons_aux, degree_cons_aux]; simp [degree, hu, hv]
        by_cases hjj : j = j₀ <;> simp [hjj]
      rw [h1]
      by_cases hjj : j = j₀ <;>
        simp only [hjj, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega
  dsimp only [patchPieceEdges]
  rw [hgen, filter_finRange_singleton j₀ _ (fun _ ↦ by simp)]
  simp

private theorem patchDeg_piece_side {c : ℕ} (sideIn : Fin c → Bool) (b : Bool) (i : Fin c) :
    degree (patchPieceEdges sideIn) (PatchV.side b i) = 1 := by
  have hgen : ∀ l : List (Fin (c + 1)),
      degree (l.flatMap fun j ↦ [(patchU sideIn j, PatchV.mid j),
        (PatchV.mid j, patchV sideIn j)]) (PatchV.side b i) =
        (l.filter fun j ↦ decide (patchU sideIn j = PatchV.side b i)).length +
          (l.filter fun j ↦ decide (patchV sideIn j = PatchV.side b i)).length := by
    intro l; induction l with
    | nil => simp [degree]
    | cons j tl ih =>
      rw [List.flatMap_cons, degree_append, ih, List.filter_cons, List.filter_cons]
      have h1 : degree [(patchU sideIn j, PatchV.mid j),
          (PatchV.mid j, patchV sideIn j)] (PatchV.side b i) =
          (if patchU sideIn j = PatchV.side b i then 1 else 0) +
            (if patchV sideIn j = PatchV.side b i then 1 else 0) := by
        rw [degree_cons_aux, degree_cons_aux]; simp [degree]
      rw [h1]
      by_cases h1' : patchU sideIn j = PatchV.side b i <;>
        by_cases h2' : patchV sideIn j = PatchV.side b i <;>
        simp only [h1', h2', decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega
  dsimp only [patchPieceEdges]
  rw [hgen]
  by_cases hb : b = sideIn i
  · subst hb
    have hfu : ((List.finRange (c + 1)).filter
        fun j ↦ decide (patchU sideIn j = PatchV.side (sideIn i) i)) = [] :=
      List.filter_eq_nil_iff.mpr fun j _ ↦ by
        simp only [decide_eq_true_eq]
        dsimp only [patchU, PatchStep.src]; split_ifs with h0
        · simp
        · intro hEq; injection hEq with hb' hi'
          have hjeq : ⟨j.val - 1, by omega⟩ = i := hi'
          rw [hjeq] at hb'; exact Bool.not_ne_self _ hb'
    have hfv : ((List.finRange (c + 1)).filter
        fun j ↦ decide (patchV sideIn j = PatchV.side (sideIn i) i)) = [⟨i.val, by omega⟩] :=
      filter_finRange_singleton ⟨i.val, by omega⟩ _ fun j ↦ by
        rw [decide_eq_true_eq, Fin.ext_iff]
        dsimp only [patchV, PatchStep.dst]; split_ifs with hjc
        · constructor <;> (intro h; first | cases h | omega)
        · constructor
          · intro hEq; injection hEq with _ hi'; exact congrArg Fin.val hi'
          · intro hEq; congr 1
            · exact congrArg sideIn (Fin.ext hEq)
            · exact Fin.ext hEq
    simp [hfu, hfv]
  · have hb' : b = !sideIn i := by cases b <;> cases h : sideIn i <;> simp_all
    subst hb'
    have hfu : ((List.finRange (c + 1)).filter
        fun j ↦ decide (patchU sideIn j = PatchV.side (!sideIn i) i)) =
        [⟨i.val + 1, by omega⟩] :=
      filter_finRange_singleton ⟨i.val + 1, by omega⟩ _ fun j ↦ by
        rw [decide_eq_true_eq, Fin.ext_iff]
        dsimp only [patchU, PatchStep.src]; split_ifs with hj0
        · constructor <;> (intro h; first | cases h | omega)
        · constructor
          · intro hEq; injection hEq with _ hi'
            have hv := congrArg Fin.val hi'; dsimp at hv; omega
          · intro hEq; congr 1
            · exact congrArg Bool.not (congrArg sideIn (Fin.ext (by dsimp; omega)))
            · exact Fin.ext (by dsimp; omega)
    have hfv : ((List.finRange (c + 1)).filter
        fun j ↦ decide (patchV sideIn j = PatchV.side (!sideIn i) i)) = [] :=
      List.filter_eq_nil_iff.mpr fun j _ ↦ by
        simp only [decide_eq_true_eq]
        dsimp only [patchV, PatchStep.dst]; split_ifs with hjc
        · simp
        · intro hEq; injection hEq with hb1 hi1
          have hjeq : ⟨j.val, by omega⟩ = i := hi1
          rw [hjeq] at hb1; exact Bool.not_ne_self _ hb1.symm
    simp [hfu, hfv]

private theorem patchDeg_non_side {c : ℕ} (hc : 0 < c) (π : Equiv.Perm (Fin c)) (x : PatchV c)
    (hx : ∀ b i, x ≠ PatchV.side b i) :
    degree (patchSpanEdges π ++ patchMatchEdges π ++ patchCrossEdges hc π) x = 0 := by
  have hgen : ∀ L : List (PatchV c × PatchV c),
      (∀ e ∈ L, e.1 ≠ x ∧ e.2 ≠ x) → degree L x = 0 := by
    intro L hL; induction L with
    | nil => simp [degree]
    | cons e tl ih =>
      rw [degree_cons_aux,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hL e List.mem_cons_self).1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hL e List.mem_cons_self).2),
        ih fun e' he' ↦ hL e' (List.mem_cons_of_mem _ he')]
  refine hgen _ fun e he ↦ ?_
  obtain ⟨⟨b₁, i₁, h1⟩, ⟨b₂, i₂, h2⟩⟩ := patchOther_sides hc π e he
  exact ⟨h1 ▸ (hx b₁ i₁).symm, h2 ▸ (hx b₂ i₂).symm⟩

private theorem patchDeg_match_side {c : ℕ} (π : Equiv.Perm (Fin c)) (b : Bool) (i : Fin c) :
    degree (patchMatchEdges π) (PatchV.side b i) =
      if (π.symm i).val < 2 * (c / 2) then 1 else 0 := by
  have hhalf_other : ∀ b' : Bool, b' ≠ b →
      degree (patchMatchHalf π b') (PatchV.side b i) = 0 := by
    intro b' hne
    have hgen : ∀ l : List (Fin (c / 2)),
        degree (l.map fun t ↦ (PatchV.side b' (π ⟨2 * t.val, by omega⟩),
          PatchV.side b' (π ⟨2 * t.val + 1, by omega⟩))) (PatchV.side b i) = 0 := by
      intro l; induction l with
      | nil => simp [degree]
      | cons t tl ih => rw [List.map_cons, degree_cons_aux, ih]; simp [hne]
    exact hgen _
  have hhalf_same : degree (patchMatchHalf π b) (PatchV.side b i) =
      if (π.symm i).val < 2 * (c / 2) then 1 else 0 := by
    have hgen : ∀ l : List (Fin (c / 2)),
        degree (l.map fun t ↦ (PatchV.side b (π ⟨2 * t.val, by omega⟩),
          PatchV.side b (π ⟨2 * t.val + 1, by omega⟩))) (PatchV.side b i) =
        (l.filter fun t ↦ decide (2 * t.val = (π.symm i).val)).length +
          (l.filter fun t ↦ decide (2 * t.val + 1 = (π.symm i).val)).length := by
      intro l; induction l with
      | nil => simp [degree]
      | cons t tl ih =>
        rw [List.map_cons, degree_cons_aux, ih, List.filter_cons, List.filter_cons]
        have h1 : (PatchV.side b (π ⟨2 * t.val, by omega⟩) = PatchV.side b i) ↔
            2 * t.val = (π.symm i).val := by
          constructor
          · intro h; injection h with _ hi; exact congrArg Fin.val (π.eq_symm_apply.mpr hi)
          · intro h; congr 1; exact π.eq_symm_apply.mp (Fin.ext h)
        have h2 : (PatchV.side b (π ⟨2 * t.val + 1, by omega⟩) = PatchV.side b i) ↔
            2 * t.val + 1 = (π.symm i).val := by
          constructor
          · intro h; injection h with _ hi; exact congrArg Fin.val (π.eq_symm_apply.mpr hi)
          · intro h; congr 1; exact π.eq_symm_apply.mp (Fin.ext h)
        simp only [h1, h2]
        by_cases hc1 : 2 * t.val = (π.symm i).val
        · have hc2 : 2 * t.val + 1 ≠ (π.symm i).val := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h, ite_eq_right_iff.mpr fun h ↦ absurd h hc2,
            decide_eq_true hc1, decide_eq_false hc2]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · by_cases hc2 : 2 * t.val + 1 = (π.symm i).val
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
              ite_eq_left_iff.mpr fun h ↦ absurd hc2 h,
              decide_eq_false hc1, decide_eq_true hc2]
            simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
              ite_eq_right_iff.mpr fun h ↦ absurd h hc2,
              decide_eq_false hc1, decide_eq_false hc2]
            simp only [Bool.false_eq_true, ↓reduceIte]
            omega
    dsimp only [patchMatchHalf]
    rw [hgen]
    by_cases hlt : (π.symm i).val < 2 * (c / 2)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      let t₀ : Fin (c / 2) := ⟨(π.symm i).val / 2, by omega⟩
      by_cases hev : (π.symm i).val % 2 = 0
      · have hf1 := filter_finRange_singleton t₀ (fun t ↦ decide (2 * t.val = (π.symm i).val))
          (fun t ↦ by rw [decide_eq_true_eq, Fin.ext_iff]; dsimp [t₀]; omega)
        have hf2 : ((List.finRange (c / 2)).filter
            fun t ↦ decide (2 * t.val + 1 = (π.symm i).val)) = [] :=
          List.filter_eq_nil_iff.mpr fun t _ ↦ by simp; omega
        simp [hf1, hf2]
      · have hf1 : ((List.finRange (c / 2)).filter
            fun t ↦ decide (2 * t.val = (π.symm i).val)) = [] :=
          List.filter_eq_nil_iff.mpr fun t _ ↦ by simp; omega
        have hf2 := filter_finRange_singleton t₀ (fun t ↦ decide (2 * t.val + 1 = (π.symm i).val))
          (fun t ↦ by rw [decide_eq_true_eq, Fin.ext_iff]; dsimp [t₀]; omega)
        simp [hf1, hf2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      have hf1 : ((List.finRange (c / 2)).filter
          fun t ↦ decide (2 * t.val = (π.symm i).val)) = [] :=
        List.filter_eq_nil_iff.mpr fun t _ ↦ by simp; omega
      have hf2 : ((List.finRange (c / 2)).filter
          fun t ↦ decide (2 * t.val + 1 = (π.symm i).val)) = [] :=
        List.filter_eq_nil_iff.mpr fun t _ ↦ by simp; omega
      simp [hf1, hf2]
  dsimp only [patchMatchEdges]
  rw [degree_append]
  cases b
  · rw [hhalf_other true (by decide), add_zero]; exact hhalf_same
  · rw [hhalf_other false (by decide), zero_add]; exact hhalf_same

private theorem patchH_even {c : ℕ} (hc : 0 < c) (sideIn : Fin c → Bool) (π : Equiv.Perm (Fin c))
    (x : PatchV c) : Even (degree (patchH hc sideIn π) x) := by
  cases x with
  | out =>
    rw [patchH_split, degree_append, patchDeg_piece_out hc sideIn,
      patchDeg_non_side hc π PatchV.out (fun _ _ ↦ by simp)]
    exact ⟨1, rfl⟩
  | mid j =>
    rw [patchH_split, degree_append, patchDeg_piece_mid sideIn j,
      patchDeg_non_side hc π (PatchV.mid j) (fun _ _ ↦ by simp)]
    exact ⟨1, rfl⟩
  | side b i =>
    have hH_deg : degree (patchH hc sideIn π) (PatchV.side b i) =
        degree (patchPieceEdges sideIn) (PatchV.side b i) +
          degree (patchSpanEdges π) (PatchV.side b i) +
          degree (patchMatchEdges π) (PatchV.side b i) +
          degree (patchCrossEdges hc π) (PatchV.side b i) := by
      simp only [patchH, degree_append]
    rw [hH_deg]
    have hspan_ev : Even (degree (patchSpanEdges π) (PatchV.side b i)) := by
      simp only [patchSpanEdges, degree_append]
      exact ⟨degree (patchSpanHalf π false) (PatchV.side b i) +
        degree (patchSpanHalf π true) (PatchV.side b i), by omega⟩
    have hrest_ev : Even (degree (patchPieceEdges sideIn) (PatchV.side b i) +
        degree (patchMatchEdges π) (PatchV.side b i) +
        degree (patchCrossEdges hc π) (PatchV.side b i)) := by
      rw [patchDeg_piece_side sideIn b i, patchDeg_match_side π b i]
      by_cases hev : c % 2 = 0
      · have hlt : (π.symm i).val < 2 * (c / 2) := by have := (π.symm i).isLt; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        dsimp only [patchCrossEdges]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
        let e0 : PatchV c × PatchV c :=
          (PatchV.side false (π ⟨0, hc⟩), PatchV.side true (π ⟨0, hc⟩))
        have h2 : degree [e0, e0] (PatchV.side b i) = 2 * degree [e0] (PatchV.side b i) := by
          rw [two_mul]; exact degree_append [e0] [e0] (PatchV.side b i)
        rw [h2]
        exact ⟨degree [e0] (PatchV.side b i) + 1, by omega⟩
      · dsimp only [patchCrossEdges]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev]
        by_cases hlt : (π.symm i).val < 2 * (c / 2)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
          have hne_last : π ⟨c - 1, by omega⟩ ≠ i := fun hEq ↦ by
            have h1 : (⟨c - 1, by omega⟩ : Fin c) = π.symm i := π.eq_symm_apply.mpr hEq
            have := congrArg Fin.val h1; dsimp at this; omega
          have hcr0 : degree [(PatchV.side false (π ⟨c - 1, by omega⟩),
              PatchV.side true (π ⟨c - 1, by omega⟩))] (PatchV.side b i) = 0 := by
            rw [degree_cons_aux]; simp [degree, hne_last]
          rw [hcr0]; exact ⟨1, rfl⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
          have heq_last : π ⟨c - 1, by omega⟩ = i :=
            π.eq_symm_apply.mp (Fin.ext (by have := (π.symm i).isLt; dsimp; omega))
          have hcr1 : degree [(PatchV.side false (π ⟨c - 1, by omega⟩),
              PatchV.side true (π ⟨c - 1, by omega⟩))] (PatchV.side b i) = 1 := by
            rw [degree_cons_aux]; cases b <;> simp [degree, heq_last]
          rw [hcr1]; exact ⟨1, rfl⟩
    rcases hspan_ev with ⟨k₁, hk₁⟩
    rcases hrest_ev with ⟨k₂, hk₂⟩
    exact ⟨k₁ + k₂, by omega⟩

private theorem patchH_piece_mem {c : ℕ} (hc : 0 < c) (sideIn : Fin c → Bool)
    (π : Equiv.Perm (Fin c)) (j : Fin (c + 1)) :
    (patchU sideIn j, PatchV.mid j) ∈ patchH hc sideIn π ∧
      (PatchV.mid j, patchV sideIn j) ∈ patchH hc sideIn π := by
  have h1 : (patchU sideIn j, PatchV.mid j) ∈ patchPieceEdges sideIn :=
    List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_cons_self⟩
  have h2 : (PatchV.mid j, patchV sideIn j) ∈ patchPieceEdges sideIn :=
    List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_cons_of_mem _ List.mem_cons_self⟩
  exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1)),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h2))⟩

private theorem patchH_conn {c : ℕ} (hc : 0 < c) (sideIn : Fin c → Bool) (π : Equiv.Perm (Fin c)) :
    ∀ x : PatchV c, Relation.EqvGen (fun a b ↦ (a, b) ∈ patchH hc sideIn π) x PatchV.out := by
  let H := patchH hc sideIn π
  have hrel : ∀ e ∈ H, Relation.EqvGen (fun a b ↦ (a, b) ∈ H) e.1 e.2 :=
    fun e he ↦ Relation.EqvGen.rel e.1 e.2 he
  have hspan_conn : ∀ (b : Bool) (t : Fin c),
      Relation.EqvGen (fun a b ↦ (a, b) ∈ H) (PatchV.side b (π ⟨0, hc⟩)) (PatchV.side b (π t)) := by
    intro b t
    have hind : ∀ (n : ℕ) (hn : n < c),
        Relation.EqvGen (fun a b ↦ (a, b) ∈ H)
          (PatchV.side b (π ⟨0, hc⟩)) (PatchV.side b (π ⟨n, hn⟩)) := by
      intro n; induction n with
      | zero => intro _; exact Relation.EqvGen.refl _
      | succ n ih =>
        intro hn
        have he : (PatchV.side b (π ⟨n, by omega⟩), PatchV.side b (π ⟨n + 1, hn⟩)) ∈
            patchSpanHalf π b :=
          List.mem_map.mpr ⟨⟨n, by omega⟩, List.mem_finRange _, rfl⟩
        have heH : (PatchV.side b (π ⟨n, by omega⟩), PatchV.side b (π ⟨n + 1, hn⟩)) ∈ H := by
          dsimp only [H, patchH, patchSpanEdges]
          cases b
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ he)))))
          · exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_append_right _ he)))
        exact Relation.EqvGen.trans _ _ _ (ih (by omega)) (hrel _ heH)
    exact hind t.val t.isLt
  have hside_all_conn : ∀ (b₁ b₂ : Bool) (i₁ i₂ : Fin c),
      Relation.EqvGen (fun a b ↦ (a, b) ∈ H) (PatchV.side b₁ i₁) (PatchV.side b₂ i₂) := by
    have hLR : Relation.EqvGen (fun a b ↦ (a, b) ∈ H)
        (PatchV.side false (π ⟨0, hc⟩)) (PatchV.side true (π ⟨0, hc⟩)) := by
      by_cases hev : c % 2 = 0
      · have he : (PatchV.side false (π ⟨0, hc⟩), PatchV.side true (π ⟨0, hc⟩)) ∈ H := by
          dsimp only [H, patchH, patchCrossEdges]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
          exact List.mem_append_right _ List.mem_cons_self
        exact hrel _ he
      · have he : (PatchV.side false (π ⟨c - 1, by omega⟩),
            PatchV.side true (π ⟨c - 1, by omega⟩)) ∈ H := by
          dsimp only [H, patchH, patchCrossEdges]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev]
          exact List.mem_append_right _ List.mem_cons_self
        exact Relation.EqvGen.trans _ _ _ (hspan_conn false ⟨c - 1, by omega⟩)
          (Relation.EqvGen.trans _ _ _ (hrel _ he)
            (Relation.EqvGen.symm _ _ (hspan_conn true ⟨c - 1, by omega⟩)))
    intro b₁ b₂ i₁ i₂
    have h1 : Relation.EqvGen (fun a b ↦ (a, b) ∈ H)
        (PatchV.side b₁ i₁) (PatchV.side b₁ (π ⟨0, hc⟩)) := by
      simpa using Relation.EqvGen.symm _ _ (hspan_conn b₁ (π.symm i₁))
    have h2 : Relation.EqvGen (fun a b ↦ (a, b) ∈ H)
        (PatchV.side b₂ (π ⟨0, hc⟩)) (PatchV.side b₂ i₂) := by
      simpa using hspan_conn b₂ (π.symm i₂)
    have hmid : Relation.EqvGen (fun a b ↦ (a, b) ∈ H)
        (PatchV.side b₁ (π ⟨0, hc⟩)) (PatchV.side b₂ (π ⟨0, hc⟩)) := by
      cases b₁ <;> cases b₂
      · exact Relation.EqvGen.refl _
      · exact hLR
      · exact Relation.EqvGen.symm _ _ hLR
      · exact Relation.EqvGen.refl _
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ hmid h2)
  have hs0_out : Relation.EqvGen (fun a b ↦ (a, b) ∈ H)
      (PatchV.side (sideIn ⟨0, hc⟩) ⟨0, hc⟩) PatchV.out := by
    let j0 : Fin (c + 1) := ⟨0, Nat.succ_pos c⟩
    have hu0 : patchU sideIn j0 = PatchV.out := by simp [patchU, PatchStep.src, j0]
    have hv0 : patchV sideIn j0 = PatchV.side (sideIn ⟨0, hc⟩) ⟨0, hc⟩ := by
      dsimp only [patchV, PatchStep.dst, j0]; split_ifs with h0
      · omega
      · rfl
    have h1 := hrel _ (patchH_piece_mem hc sideIn π j0).1
    have h2 := hrel _ (patchH_piece_mem hc sideIn π j0).2
    rw [hu0] at h1; rw [hv0] at h2
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h1 h2)
  intro x
  cases x with
  | out => exact Relation.EqvGen.refl _
  | side b i =>
    exact Relation.EqvGen.trans _ _ _ (hside_all_conn b (sideIn ⟨0, hc⟩) i ⟨0, hc⟩) hs0_out
  | mid j =>
    have h1 := hrel _ (patchH_piece_mem hc sideIn π j).1
    rcases hju : patchU sideIn j with _ | ⟨b, i⟩ | _
    · rw [hju] at h1; exact Relation.EqvGen.symm _ _ h1
    · rw [hju] at h1
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1)
        (Relation.EqvGen.trans _ _ _ (hside_all_conn b (sideIn ⟨0, hc⟩) i ⟨0, hc⟩) hs0_out)
    · dsimp only [patchU, PatchStep.src] at hju; split_ifs at hju

private theorem patchH_bridge_cost_le {c : ℕ} (hc : 0 < c) {lo hi : ℝ} {y : Fin c → ℝ}
    (hy : ∀ i, lo ≤ y i ∧ y i ≤ hi) (sideIn : Fin c → Bool) :
    ((patchH hc sideIn (Tuple.sort y)).map fun e ↦ patchBridgeCost y e.1 e.2).sum ≤
      6 * (hi - lo) := by
  let π : Equiv.Perm (Fin c) := Tuple.sort y
  have hπ_mono : Monotone fun t : Fin c ↦ y (π t) := fun a b hab ↦ Tuple.monotone_sort y hab
  have hspan_cost : ∀ b : Bool,
      ((patchSpanHalf π b).map fun e ↦ patchBridgeCost y e.1 e.2).sum ≤ hi - lo := by
    intro b
    have hmap : ((patchSpanHalf π b).map fun e ↦ patchBridgeCost y e.1 e.2).sum =
        ∑ t : Fin (c - 1), (y (π ⟨t.val + 1, by omega⟩) - y (π ⟨t.val, by omega⟩)) := by
      dsimp only [patchSpanHalf]
      rw [List.map_map, ← List.sum_ofFn]
      have hof : (List.finRange (c - 1)).map
            ((fun e : PatchV c × PatchV c ↦ patchBridgeCost y e.1 e.2) ∘
              fun t : Fin (c - 1) ↦
                (PatchV.side b (π ⟨t.val, by omega⟩),
                  PatchV.side b (π ⟨t.val + 1, by omega⟩))) =
          List.ofFn (fun t : Fin (c - 1) ↦
            y (π ⟨t.val + 1, by omega⟩) - y (π ⟨t.val, by omega⟩)) := by
        refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_def,
          patchBridgeCost, ↓reduceIte, Fin.val_cast]
        have hle : y (π ⟨i, by simp at hi1; omega⟩) ≤ y (π ⟨i + 1, by simp at hi1; omega⟩) :=
          hπ_mono (Fin.le_def.mpr (by dsimp; omega))
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [hof]
    rw [hmap, telescope_sum_fin hc (fun t ↦ y (π t)) (c - 1) (by omega)]
    linarith [(hy (π ⟨c - 1, by omega⟩)).2, (hy (π ⟨0, hc⟩)).1]
  have hmatch_cost : ∀ b : Bool,
      ((patchMatchHalf π b).map fun e ↦ patchBridgeCost y e.1 e.2).sum ≤ hi - lo := by
    intro b
    have hmap : ((patchMatchHalf π b).map fun e ↦ patchBridgeCost y e.1 e.2).sum =
        ∑ t : Fin (c / 2), (y (π ⟨2 * t.val + 1, by omega⟩) - y (π ⟨2 * t.val, by omega⟩)) := by
      dsimp only [patchMatchHalf]
      rw [List.map_map, ← List.sum_ofFn]
      have hof : (List.finRange (c / 2)).map
            ((fun e : PatchV c × PatchV c ↦ patchBridgeCost y e.1 e.2) ∘
              fun t : Fin (c / 2) ↦
                (PatchV.side b (π ⟨2 * t.val, by omega⟩),
                  PatchV.side b (π ⟨2 * t.val + 1, by omega⟩))) =
          List.ofFn (fun t : Fin (c / 2) ↦
            y (π ⟨2 * t.val + 1, by omega⟩) - y (π ⟨2 * t.val, by omega⟩)) := by
        refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Function.comp_def,
          patchBridgeCost, ↓reduceIte, Fin.val_cast]
        have hle : y (π ⟨2 * i, by simp at hi1; omega⟩) ≤
            y (π ⟨2 * i + 1, by simp at hi1; omega⟩) :=
          hπ_mono (Fin.le_def.mpr (by dsimp; omega))
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [hof]
    rw [hmap]
    let emb : Fin (c / 2) → Fin (c - 1) := fun t ↦ ⟨2 * t.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun t₁ t₂ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
    have hle_sum : ∑ t : Fin (c / 2),
          (y (π ⟨2 * t.val + 1, by omega⟩) - y (π ⟨2 * t.val, by omega⟩)) ≤
        ∑ s : Fin (c - 1), (y (π ⟨s.val + 1, by omega⟩) - y (π ⟨s.val, by omega⟩)) := by
      have hsum_img : ∑ t : Fin (c / 2),
            (y (π ⟨2 * t.val + 1, by omega⟩) - y (π ⟨2 * t.val, by omega⟩)) =
          ∑ s ∈ Finset.univ.image emb,
            (y (π ⟨s.val + 1, by omega⟩) - y (π ⟨s.val, by omega⟩)) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h)]
      rw [hsum_img]
      exact Finset.sum_le_univ_sum_of_nonneg fun s ↦
        sub_nonneg.mpr (hπ_mono (Fin.le_def.mpr (by dsimp; omega)))
    rw [telescope_sum_fin hc (fun t ↦ y (π t)) (c - 1) (by omega)] at hle_sum
    linarith [(hy (π ⟨c - 1, by omega⟩)).2, (hy (π ⟨0, hc⟩)).1]
  have hp0 : ((patchPieceEdges sideIn).map fun e ↦ patchBridgeCost y e.1 e.2).sum = 0 := by
    apply List.sum_eq_zero; intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp he
    rcases List.mem_cons.mp hj with rfl | hj2
    · cases patchU sideIn j <;> simp [patchBridgeCost]
    · simp only [List.mem_singleton] at hj2; subst hj2
      cases patchV sideIn j <;> simp [patchBridgeCost]
  have hcr0 : ((patchCrossEdges hc π).map fun e ↦ patchBridgeCost y e.1 e.2).sum = 0 := by
    dsimp only [patchCrossEdges]; split_ifs <;> simp [patchBridgeCost]
  change ((patchH hc sideIn π).map fun e ↦ patchBridgeCost y e.1 e.2).sum ≤ 6 * (hi - lo)
  simp only [patchH, patchSpanEdges, patchMatchEdges, List.map_append, List.sum_append, hp0, hcr0,
    zero_add, add_zero]
  linarith [hspan_cost false, hspan_cost true, hmatch_cost false, hmatch_cost true]

private theorem patchH_cross_cost_eq {c : ℕ} (hc : 0 < c) (sideIn : Fin c → Bool)
    (π : Equiv.Perm (Fin c)) :
    ((patchH hc sideIn π).map fun e ↦ patchCrossCost e.1 e.2).sum =
      if c % 2 = 0 then (2 : ℝ) else 1 := by
  have hp0 : ((patchPieceEdges sideIn).map fun e ↦ patchCrossCost e.1 e.2).sum = 0 := by
    apply List.sum_eq_zero; intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp he
    rcases List.mem_cons.mp hj with rfl | hj2
    · cases patchU sideIn j <;> simp [patchCrossCost]
    · simp only [List.mem_singleton] at hj2; subst hj2
      cases patchV sideIn j <;> simp [patchCrossCost]
  have hsp0 : ∀ b : Bool,
      ((patchSpanHalf π b).map fun e ↦ patchCrossCost e.1 e.2).sum = 0 := by
    intro b; apply List.sum_eq_zero; intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp he; simp [patchCrossCost]
  have hmt0 : ∀ b : Bool,
      ((patchMatchHalf π b).map fun e ↦ patchCrossCost e.1 e.2).sum = 0 := by
    intro b; apply List.sum_eq_zero; intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp he; simp [patchCrossCost]
  simp only [patchH, patchSpanEdges, patchMatchEdges, List.map_append, List.sum_append, hp0, hsp0,
    hmt0, zero_add, add_zero]
  dsimp only [patchCrossEdges]; split_ifs
  · simp [patchCrossCost]; norm_num
  · simp [patchCrossCost]

private theorem patchH_cross_edge_idx {c : ℕ} (hc : 0 < c) (sideIn : Fin c → Bool)
    (π : Equiv.Perm (Fin c)) {b₁ b₂ : Bool} {i₁ i₂ : Fin c} (hneb : b₁ ≠ b₂)
    (hmem : (PatchV.side b₁ i₁, PatchV.side b₂ i₂) ∈ patchH hc sideIn π ∨
      (PatchV.side b₂ i₂, PatchV.side b₁ i₁) ∈ patchH hc sideIn π) :
    i₁ = patchCrossIdx hc π ∧ i₂ = patchCrossIdx hc π := by
  have hnot : ∀ e ∈ patchPieceEdges sideIn ++ patchSpanEdges π ++ patchMatchEdges π,
      ∀ b₁' b₂' i₁' i₂', b₁' ≠ b₂' → e ≠ (PatchV.side b₁' i₁', PatchV.side b₂' i₂') := by
    intro e he b₁' b₂' i₁' i₂' hnb
    have h1 : e ∈ patchPieceEdges sideIn ∨ e ∈ patchSpanEdges π ∨ e ∈ patchMatchEdges π := by
      simpa [List.mem_append, or_assoc] using he
    rcases h1 with hp | hs | hm
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hp
      rcases List.mem_cons.mp hj with rfl | hj2
      · simp
      · simp only [List.mem_singleton] at hj2; subst hj2; simp
    · simp only [patchSpanEdges, patchSpanHalf, List.mem_append, List.mem_map] at hs
      rcases hs with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        (intro hEq; cases hEq; exact hnb rfl)
    · simp only [patchMatchEdges, patchMatchHalf, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        (intro hEq; cases hEq; exact hnb rfl)
  have hcr : (PatchV.side b₁ i₁, PatchV.side b₂ i₂) ∈ patchCrossEdges hc π ∨
      (PatchV.side b₂ i₂, PatchV.side b₁ i₁) ∈ patchCrossEdges hc π := by
    rcases hmem with h1 | h2
    · rcases (by simpa [patchH, List.mem_append, or_assoc] using h1 :
          _ ∈ patchPieceEdges sideIn ++ patchSpanEdges π ++ patchMatchEdges π ∨
          _ ∈ patchCrossEdges hc π) with hn | hcc
      · exact absurd rfl (hnot _ hn b₁ b₂ i₁ i₂ hneb)
      · exact Or.inl hcc
    · rcases (by simpa [patchH, List.mem_append, or_assoc] using h2 :
          _ ∈ patchPieceEdges sideIn ++ patchSpanEdges π ++ patchMatchEdges π ∨
          _ ∈ patchCrossEdges hc π) with hn | hcc
      · exact absurd rfl (hnot _ hn b₂ b₁ i₂ i₁ hneb.symm)
      · exact Or.inr hcc
  dsimp only [patchCrossEdges, patchCrossIdx] at hcr ⊢
  split_ifs at hcr ⊢ <;> simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, PatchV.side.injEq] at hcr
  · rcases hcr with (⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩) |
        (⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩) <;> exact ⟨rfl, rfl⟩
  · rcases hcr with ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ <;> exact ⟨rfl, rfl⟩

private theorem patchH_second_mid {c : ℕ} (hc : 0 < c) (sideIn : Fin c → Bool)
    (π : Equiv.Perm (Fin c)) {C : List (PatchV c)} (hC : IsEulerCircuit (patchH hc sideIn π)
      PatchV.out C) (hlen : 3 ≤ C.length) :
    C[1]'(by omega) = PatchV.mid ⟨0, Nat.succ_pos c⟩ ∨
    C[1]'(by omega) = PatchV.mid ⟨c, Nat.lt_succ_self c⟩ := by
  have h0 : C[0]'(by omega) = PatchV.out := by
    have := hC.head
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have he_cp := getElem_zero_one_mem_consecutivePairs C (by omega)
  have he_H : undirected (C[0]'(by omega), C[1]'(by omega)) ∈ (patchH hc sideIn π).map undirected :=
    hC.perm.mem_iff.mp (List.mem_map.mpr ⟨_, he_cp, rfl⟩)
  obtain ⟨e, heH, heq⟩ := List.mem_map.mp he_H
  rw [h0] at heq
  have he_piece : e ∈ patchPieceEdges sideIn := by
    rw [patchH_split, List.mem_append] at heH
    rcases heH with hp | ho
    · exact hp
    · exfalso
      obtain ⟨⟨b₁, i₁, h1⟩, ⟨b₂, i₂, h2⟩⟩ := patchOther_sides hc π e ho
      rw [undirected, undirected, Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · rw [h1] at ha; exact absurd ha (by simp)
      · rw [h2] at hb; exact absurd hb (by simp)
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp he_piece
  rcases List.mem_cons.mp hj with rfl | hj2
  · rw [undirected, undirected, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨_, h2⟩
    · dsimp only at h1 h2
      have hj0 : j.val = 0 := by
        dsimp only [patchU, PatchStep.src] at h1; split_ifs at h1; assumption
      left; rw [← h2]; congr 1; exact Fin.ext hj0
    · dsimp only at h2; exact absurd h2 (by simp)
  · simp only [List.mem_singleton] at hj2; subst hj2
    rw [undirected, undirected, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · dsimp only at h1; exact absurd h1 (by simp)
    · dsimp only at h1 h2
      have hjc : j.val = c := by
        dsimp only [patchV, PatchStep.dst] at h2; split_ifs at h2; assumption
      right; rw [← h1]; congr 1; exact Fin.ext hjc

private theorem patchH_uv_ne {c : ℕ} (hc : 0 < c) (sideIn : Fin c → Bool) (j : Fin (c + 1)) :
    patchU sideIn j ≠ patchV sideIn j := by
  dsimp only [patchU, patchV, PatchStep.src, PatchStep.dst]
  split_ifs with h0 hc'
  · omega
  · simp
  · simp
  · intro hEq; injection hEq with _ hi; have := congrArg Fin.val hi; dsimp at this; omega

private theorem patchH_mid_surround {c : ℕ} (hc : 0 < c) (sideIn : Fin c → Bool)
    (π : Equiv.Perm (Fin c)) {C : List (PatchV c)} (hC : IsEulerCircuit (patchH hc sideIn π)
      PatchV.out C) :
    ∀ (i : ℕ) (hi : i + 2 < C.length) (j : Fin (c + 1)),
      C[i + 1]'(by omega) = PatchV.mid j →
      (C[i]'(by omega) = patchU sideIn j ∧ C[i + 2]'hi = patchV sideIn j) ∨
      (C[i]'(by omega) = patchV sideIn j ∧ C[i + 2]'hi = patchU sideIn j) := by
  have hmem_H : ∀ e ∈ C.consecutivePairs,
      e ∈ patchH hc sideIn π ∨ e.swap ∈ patchH hc sideIn π := by
    intro e he
    have h1 := hC.perm.mem_iff.mp (List.mem_map.mpr ⟨e, he, rfl⟩)
    obtain ⟨e', he'H, heq⟩ := List.mem_map.mp h1
    rw [undirected, undirected, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact (Prod.ext h1 h2) ▸ he'H
    · right; exact (show e' = e.swap from Prod.ext h1 h2) ▸ he'H
  have hmid_nb : ∀ (j : Fin (c + 1)) (x : PatchV c),
      ((x, PatchV.mid j) ∈ patchH hc sideIn π ∨ (PatchV.mid j, x) ∈ patchH hc sideIn π) →
      x = patchU sideIn j ∨ x = patchV sideIn j := by
    intro j x hmem
    have hpiece : (x, PatchV.mid j) ∈ patchPieceEdges sideIn ∨
        (PatchV.mid j, x) ∈ patchPieceEdges sideIn := by
      rcases hmem with h1 | h2
      · rw [patchH_split, List.mem_append] at h1
        rcases h1 with hp | ho
        · exact Or.inl hp
        · obtain ⟨_, ⟨_, _, hm⟩⟩ := patchOther_sides hc π _ ho; cases hm
      · rw [patchH_split, List.mem_append] at h2
        rcases h2 with hp | ho
        · exact Or.inr hp
        · obtain ⟨⟨_, _, hm⟩, _⟩ := patchOther_sides hc π _ ho; cases hm
    rcases hpiece with h1 | h2
    · obtain ⟨j', _, hj'⟩ := List.mem_flatMap.mp h1
      rcases List.mem_cons.mp hj' with hEq | hj2
      · have hjeq : j' = j := by
          have := congrArg Prod.snd hEq; dsimp only at this; injection this with hj; exact hj.symm
        have hxeq : x = patchU sideIn j' := congrArg Prod.fst hEq
        left; rw [hxeq, hjeq]
      · simp only [List.mem_singleton] at hj2
        have hx_ne : patchV sideIn j' ≠ PatchV.mid j := by
          dsimp only [patchV, PatchStep.dst]; split_ifs <;> simp
        exact absurd (congrArg Prod.snd hj2).symm hx_ne
    · obtain ⟨j', _, hj'⟩ := List.mem_flatMap.mp h2
      rcases List.mem_cons.mp hj' with hEq | hj2
      · have hu_ne : patchU sideIn j' ≠ PatchV.mid j := by
          dsimp only [patchU, PatchStep.src]; split_ifs <;> simp
        exact absurd (congrArg Prod.fst hEq).symm hu_ne
      · simp only [List.mem_singleton] at hj2
        have hjeq : j' = j := by
          have := congrArg Prod.fst hj2; dsimp only at this; injection this with hj; exact hj.symm
        have hxeq : x = patchV sideIn j' := congrArg Prod.snd hj2
        right; rw [hxeq, hjeq]
  intro i hi j hmid
  have he1 : (C[i]'(by omega), PatchV.mid j) ∈ C.consecutivePairs := by
    have h1 := getElem_pair_mem_consecutivePairs C i (by omega)
    rwa [hmid] at h1
  have he2 : (PatchV.mid j, C[i + 2]'hi) ∈ C.consecutivePairs := by
    have h1 := getElem_pair_mem_consecutivePairs C (i + 1) hi
    rwa [hmid] at h1
  have hnb1 := hmid_nb j (C[i]'(by omega)) (by simpa [Prod.swap] using hmem_H _ he1)
  have hnb2 := hmid_nb j (C[i + 2]'hi) (by simpa [Prod.swap, or_comm] using hmem_H _ he2)
  have hne_end : C[i]'(by omega) ≠ C[i + 2]'hi := by
    intro hEq
    set target : Sym2 (PatchV c) := undirected (C[i]'(by omega), PatchV.mid j)
    have hcnt_C : 2 ≤ (C.consecutivePairs.map undirected).count target := by
      have h := count_undirected_ge_two_of_return C i hi hEq
      rwa [hmid] at h
    have hcnt_H : ((patchH hc sideIn π).map undirected).count target ≤ 1 := by
      have h0_other : ((patchSpanEdges π ++ patchMatchEdges π ++ patchCrossEdges hc π).map
          undirected).count target = 0 :=
        List.count_eq_zero.mpr fun hm ↦ by
          obtain ⟨e, he, heq'⟩ := List.mem_map.mp hm
          obtain ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ := patchOther_sides hc π e he
          dsimp only [target] at heq'
          rw [undirected, undirected, Sym2.eq_iff] at heq'
          rcases heq' with ⟨_, hb⟩ | ⟨ha, _⟩
          · rw [h2] at hb; exact absurd hb (by simp)
          · rw [h1] at ha; exact absurd ha (by simp)
      rw [patchH_split, List.map_append, List.count_append, h0_other, add_zero]
      have hgen : ∀ l : List (Fin (c + 1)),
          ((l.flatMap fun j' ↦ [(patchU sideIn j', PatchV.mid j'),
            (PatchV.mid j', patchV sideIn j')]).map undirected).count target ≤
            (l.filter fun j' ↦ decide (j' = j)).length := by
        intro l; induction l with
        | nil => simp
        | cons j' tl ih =>
          rw [List.flatMap_cons, List.map_append, List.count_append, List.filter_cons]
          by_cases hjj : j' = j
          · subst j'
            have hne_pair : undirected (patchU sideIn j, PatchV.mid j) ≠
                undirected (PatchV.mid j, patchV sideIn j) := by
              intro hEq'
              rw [undirected, undirected, Sym2.eq_iff] at hEq'
              rcases hEq' with ⟨h1, _⟩ | ⟨h1, _⟩
              · dsimp only [patchU, PatchStep.src] at h1; split_ifs at h1
              · exact patchH_uv_ne hc sideIn j h1
            have hc1 : ([(patchU sideIn j, PatchV.mid j),
                (PatchV.mid j, patchV sideIn j)].map undirected).count target ≤ 1 := by
              simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil, beq_iff_eq]
              by_cases h1 : undirected (patchU sideIn j, PatchV.mid j) = target
              · have h2 : undirected (PatchV.mid j, patchV sideIn j) ≠ target := h1 ▸ hne_pair.symm
                simp only [h1, h2, ↓reduceIte]; omega
              · simp only [h1, ↓reduceIte]; split_ifs <;> omega
            simp only [decide_true, ↓reduceIte, List.length_cons]; omega
          · have h0 : ([(patchU sideIn j', PatchV.mid j'),
                (PatchV.mid j', patchV sideIn j')].map undirected).count target = 0 := by
              refine List.count_eq_zero.mpr fun hm ↦ ?_
              simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
              obtain ⟨e, rfl | rfl, hEq'⟩ := hm
              · dsimp only [target] at hEq'
                rw [undirected, undirected, Sym2.eq_iff] at hEq'
                rcases hEq' with ⟨_, h2⟩ | ⟨h1, _⟩
                · injection h2 with hj'; exact hjj hj'
                · dsimp only [patchU, PatchStep.src] at h1; split_ifs at h1
              · dsimp only [target] at hEq'
                rw [undirected, undirected, Sym2.eq_iff] at hEq'
                rcases hEq' with ⟨_, h2⟩ | ⟨h1, _⟩
                · dsimp only [patchV, PatchStep.dst] at h2; split_ifs at h2
                · injection h1 with hj'; exact hjj hj'
            simp only [hjj, decide_false, Bool.false_eq_true, ↓reduceIte, h0, zero_add]
            exact ih
      have hle := hgen (List.finRange (c + 1))
      rw [filter_finRange_singleton j _ (fun _ ↦ by simp)] at hle
      exact hle.trans (by simp)
    rw [hC.perm.count_eq] at hcnt_C; omega
  rcases hnb1 with h1 | h1 <;> rcases hnb2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne_end
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (h1.trans h2.symm) hne_end

private def DecodeSpec {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ) (sideIn : Fin c → Bool)
    (π : Equiv.Perm (Fin c)) (l : List (PatchV c)) (steps : List (PatchStep c)) : Prop :=
  steps ≠ [] ∧
  (∀ (hne : steps ≠ []), some ((steps.head hne).src sideIn) = l.head?) ∧
  (∀ (hne : steps ≠ []), (steps.getLast hne).dst sideIn = PatchV.out) ∧
  (∀ (i : ℕ) (hi : i + 1 < steps.length),
    (steps[i]'(by omega)).dst sideIn = (steps[i + 1]'hi).src sideIn) ∧
  (∀ j : Fin (c + 1),
    (steps.filter fun st ↦ match st with | .piece j' _ => decide (j' = j) | _ => false).length =
      (l.filter fun x ↦ decide (x = PatchV.mid j)).length) ∧
  ((steps.filter fun st ↦ match st with | .cross _ _ => true | _ => false).length : ℝ) =
    (l.consecutivePairs.map fun e ↦ patchCrossCost e.1 e.2).sum ∧
  (∀ i b, .cross i b ∈ steps → i = patchCrossIdx hc π) ∧
  (steps.map fun st ↦ match st with | .sameSide _ i₁ i₂ => |y i₁ - y i₂| | _ => 0).sum =
    (l.consecutivePairs.map fun e ↦ patchBridgeCost y e.1 e.2).sum

private theorem patchH_decode_spec {c : ℕ} (hc : 0 < c) (y : Fin c → ℝ) (sideIn : Fin c → Bool)
    (π : Equiv.Perm (Fin c)) :
    ∀ (m : ℕ) (l : List (PatchV c)), l.length = m →
      2 ≤ l.length →
      (∀ x, l.head? = some x → ∀ j, x ≠ PatchV.mid j) →
      l.getLast? = some PatchV.out →
      (∀ i (_ : 0 < i) (hi2 : i + 1 < l.length), l[i]'(by omega) ≠ PatchV.out) →
      (∀ e ∈ l.consecutivePairs, e ∈ patchH hc sideIn π ∨ e.swap ∈ patchH hc sideIn π) →
      (∀ i (hi : i + 2 < l.length) (j : Fin (c + 1)), l[i + 1]'(by omega) = PatchV.mid j →
        (l[i]'(by omega) = patchU sideIn j ∧ l[i + 2]'hi = patchV sideIn j) ∨
        (l[i]'(by omega) = patchV sideIn j ∧ l[i + 2]'hi = patchU sideIn j)) →
      DecodeSpec hc y sideIn π l (decodePatchSteps sideIn l) := by
  have hno_edge_out : ∀ x : PatchV c, (∀ j, x ≠ PatchV.mid j) →
      ¬((x, PatchV.out) ∈ patchH hc sideIn π ∨ (PatchV.out, x) ∈ patchH hc sideIn π) := by
    intro x hx hmem
    rcases hmem with h1 | h2
    · rw [patchH_split, List.mem_append] at h1
      rcases h1 with hp | ho
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hp
        rcases List.mem_cons.mp hj with hEq | hj2
        · injection hEq with _ h2; cases h2
        · simp only [List.mem_singleton] at hj2
          injection hj2 with h1 _; exact hx j h1
      · obtain ⟨_, ⟨_, _, h2⟩⟩ := patchOther_sides hc π _ ho; cases h2
    · rw [patchH_split, List.mem_append] at h2
      rcases h2 with hp | ho
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hp
        rcases List.mem_cons.mp hj with hEq | hj2
        · injection hEq with _ h2; exact hx j h2
        · simp only [List.mem_singleton] at hj2
          injection hj2 with h1 _; cases h1
      · obtain ⟨⟨_, _, h1⟩, _⟩ := patchOther_sides hc π _ ho; cases h1
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro l hn hlen hhd_nm hgl hno_out hmem_cp hmid_sur
    cases l with
    | nil => simp at hlen
    | cons u tl =>
      cases tl with
      | nil => simp at hlen
      | cons v tl' =>
        cases tl' with
        | nil =>
          exfalso
          have hv_out : v = PatchV.out := by simpa using hgl
          subst hv_out
          have hcp0 := hmem_cp (u, PatchV.out) (by simp [List.consecutivePairs])
          exact hno_edge_out u (hhd_nm u rfl) (by simpa [Prod.swap] using hcp0)
        | cons w rest =>
          have hu_nm : ∀ j, u ≠ PatchV.mid j := hhd_nm u rfl
          have hv_ne_out : v ≠ PatchV.out := hno_out 1 (by omega) (by simp)
          cases hv : v with
          | out => exact absurd hv hv_ne_out
          | side b₂ i₂ =>
            have hu_ne_out : u ≠ PatchV.out := by
              intro hEq; subst hEq
              have hcp0 := hmem_cp (PatchV.out, PatchV.side b₂ i₂)
                (by simp [List.consecutivePairs, hv])
              exact hno_edge_out (PatchV.side b₂ i₂) (fun _ ↦ by simp)
                (by simpa [Prod.swap, or_comm] using hcp0)
            cases hu : u with
            | out => exact absurd hu hu_ne_out
            | mid j => exact absurd hu (hu_nm j)
            | side b₁ i₁ =>
              let st0 : PatchStep c := if b₁ = b₂ then .sameSide b₁ i₁ i₂ else .cross i₁ b₁
              have hrec := ih (w :: rest).length.succ (by simp [← hn]) (v :: w :: rest) rfl
                (by simp) (fun x hx j ↦ by
                  simp only [List.head?_cons, Option.some.injEq, hv] at hx; subst hx; simp)
                (by simpa [List.getLast?_cons_cons] using hgl)
                (fun i hi1 hi2 ↦ hno_out (i + 1) (by omega) (by simp at hi2 ⊢; omega))
                (fun e he ↦ hmem_cp e (List.mem_cons_of_mem _ he))
                (fun i hi j hj ↦ hmid_sur (i + 1) (by simp at hi ⊢; omega) j hj)
              obtain ⟨hstep_ne, hstep_src, hstep_dst, hstep_ch, hstep_mid, hstep_cr,
                hstep_cidx, hstep_br⟩ := hrec
              have hdec : decodePatchSteps sideIn
                  (PatchV.side b₁ i₁ :: PatchV.side b₂ i₂ :: w :: rest) =
                  st0 :: decodePatchSteps sideIn (v :: w :: rest) := by
                rw [hv]; rfl
              rw [hdec]; unfold DecodeSpec
              have hst0_src : st0.src sideIn = PatchV.side b₁ i₁ := by
                dsimp only [st0]; split_ifs <;> rfl
              have hcross_idx_if : b₁ ≠ b₂ → i₁ = patchCrossIdx hc π ∧ i₂ = patchCrossIdx hc π :=
                fun hbb ↦ patchH_cross_edge_idx hc sideIn π hbb (by
                  simpa [Prod.swap] using hmem_cp (PatchV.side b₁ i₁, PatchV.side b₂ i₂)
                    (by simp [List.consecutivePairs, hu, hv]))
              have hst0_dst : st0.dst sideIn = PatchV.side b₂ i₂ := by
                dsimp only [st0]; split_ifs with hbb
                · subst hbb; rfl
                · have hne_b : b₂ = !b₁ := by
                    cases b₁ <;> cases b₂ <;> first | rfl | exact absurd rfl hbb
                  obtain ⟨hi1, hi2⟩ := hcross_idx_if hbb
                  have hi_eq : i₁ = i₂ := hi1.trans hi2.symm
                  subst hi_eq; simp [PatchStep.dst, hne_b]
              refine ⟨List.cons_ne_nil _ _, fun _ ↦ by simp [hst0_src],
                fun _ ↦ by rw [List.getLast_cons hstep_ne]; exact hstep_dst hstep_ne,
                fun i hi ↦ ?_, fun j ↦ ?_, ?_, ?_, ?_⟩
              · cases i with
                | zero =>
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ, hst0_dst]
                  have h1 := hstep_src hstep_ne
                  have hvh : (v :: w :: rest).head? = some (PatchV.side b₂ i₂) := by simp [hv]
                  rw [List.head_eq_getElem, hvh] at h1
                  exact (Option.some.inj h1).symm
                | succ i' => exact hstep_ch i' (by simpa using hi)
              · rw [List.filter_cons, List.filter_cons]
                have hst0_np : (fun st : PatchStep c ↦ match st with
                    | .piece j' _ => decide (j' = j) | _ => false) st0 = false := by
                  dsimp only [st0]; split_ifs <;> rfl
                have hne_m : PatchV.side b₁ i₁ ≠ PatchV.mid j := by simp
                dsimp only at hst0_np
                rw [hst0_np, decide_eq_false hne_m]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hfl_v : ((PatchV.side b₂ i₂ :: w :: rest).filter
                    fun x ↦ decide (x = PatchV.mid j)) =
                    ((v :: w :: rest).filter fun x ↦ decide (x = PatchV.mid j)) := by rw [hv]
                rw [hfl_v]; exact hstep_mid j
              · rw [List.filter_cons, List.consecutivePairs_cons_cons, List.map_cons,
                  List.sum_cons]
                have hcp_v : (PatchV.side b₂ i₂ :: w :: rest).consecutivePairs =
                    (v :: w :: rest).consecutivePairs := by rw [hv]
                rw [hcp_v, ← hstep_cr]
                by_cases hbb : b₁ = b₂
                · simp [st0, hbb, patchCrossCost]
                · simp [st0, hbb, patchCrossCost]; ring
              · intro i' b' hmem
                rcases List.mem_cons.mp hmem with hEq | htl
                · by_cases hbb : b₁ = b₂
                  · simp [st0, hbb] at hEq
                  · simp only [st0, hbb, ↓reduceIte, PatchStep.cross.injEq] at hEq
                    rw [hEq.1]; exact (hcross_idx_if hbb).1
                · exact hstep_cidx i' b' htl
              · rw [List.map_cons, List.sum_cons, List.consecutivePairs_cons_cons, List.map_cons,
                  List.sum_cons]
                have hcp_v : (PatchV.side b₂ i₂ :: w :: rest).consecutivePairs =
                    (v :: w :: rest).consecutivePairs := by rw [hv]
                rw [hcp_v, ← hstep_br]
                by_cases hbb : b₁ = b₂ <;> simp [st0, hbb, patchBridgeCost]
          | mid j =>
            have hsur := hmid_sur 0 (by simp) j (by simpa using hv)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hsur
            let rev : Bool := decide (u ≠ patchU sideIn j)
            have hst0_eq : PatchStep.src sideIn (.piece j rev) = u ∧
                PatchStep.dst sideIn (.piece j rev) = w := by
              rcases hsur with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [rev, patchU, patchV]
              · have hne_uv : patchV sideIn j ≠ patchU sideIn j := (patchH_uv_ne hc sideIn j).symm
                simp only [rev, hne_uv, ne_eq, not_false_eq_true, decide_true]
                dsimp only [patchU, patchV, PatchStep.src, PatchStep.dst]; exact ⟨rfl, rfl⟩
            have hdec : decodePatchSteps sideIn (u :: PatchV.mid j :: w :: rest) =
                .piece j rev :: decodePatchSteps sideIn (w :: rest) := by
              cases hu : u with
              | out => simp [decodePatchSteps, rev, patchU, hu]
              | side _ _ => simp [decodePatchSteps, rev, patchU, hu]
              | mid j' => exact absurd hu (hu_nm j')
            rw [hdec]; unfold DecodeSpec
            cases rest with
            | nil =>
              have hw_out : w = PatchV.out := by simpa using hgl
              have hdec_nil : decodePatchSteps sideIn [w] = [] := rfl
              rw [hdec_nil]
              refine ⟨List.cons_ne_nil _ _, fun _ ↦ by simp [hst0_eq.1],
                fun _ ↦ by simp [hst0_eq.2, hw_out], fun i hi ↦ by simp at hi, fun j' ↦ ?_,
                ?_, ?_, ?_⟩
              · simp only [List.filter_cons, List.filter_nil, hu_nm j', hw_out]
                have hw_nm : PatchV.out ≠ PatchV.mid j' := by simp
                by_cases hjj : j = j'
                · subst hjj; simp [hw_nm]
                · simp [hjj, hw_nm]
              · simp [List.consecutivePairs, patchCrossCost]
              · intro _ _ hmem; simp at hmem
              · simp [List.consecutivePairs, patchBridgeCost]
            | cons w2 rest' =>
              have hw_nm : ∀ j', w ≠ PatchV.mid j' := by
                intro j' hwm
                rcases hsur with ⟨_, hwv⟩ | ⟨_, hwu⟩
                · rw [hwv] at hwm; dsimp only [patchV, PatchStep.dst] at hwm
                  split_ifs at hwm
                · rw [hwu] at hwm; dsimp only [patchU, PatchStep.src] at hwm
                  split_ifs at hwm
              have hrec := ih (w :: w2 :: rest').length (by simp [← hn]) (w :: w2 :: rest') rfl
                (by simp) (fun x hx j' ↦ by
                  simp only [List.head?_cons, Option.some.injEq] at hx; subst hx; exact hw_nm j')
                (by simpa [List.getLast?_cons_cons] using hgl)
                (fun i hi1 hi2 ↦ hno_out (i + 2) (by omega) (by simp at hi2 ⊢; omega))
                (fun e he ↦ hmem_cp e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
                (fun i hi j' hj' ↦ hmid_sur (i + 2) (by simp at hi ⊢; omega) j' hj')
              obtain ⟨hstep_ne, hstep_src, hstep_dst, hstep_ch, hstep_mid, hstep_cr,
                hstep_cidx, hstep_br⟩ := hrec
              refine ⟨List.cons_ne_nil _ _, fun _ ↦ by simp [hst0_eq.1],
                fun _ ↦ by rw [List.getLast_cons hstep_ne]; exact hstep_dst hstep_ne,
                fun i hi ↦ ?_, fun j' ↦ ?_, ?_, ?_, ?_⟩
              · cases i with
                | zero =>
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ, hst0_eq.2]
                  have h1 := hstep_src hstep_ne
                  rw [List.head_eq_getElem] at h1
                  exact (Option.some.inj h1).symm
                | succ i' => exact hstep_ch i' (by simpa using hi)
              · rw [List.filter_cons, List.filter_cons, List.filter_cons]
                simp only [hu_nm j', decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases hjj : j = j'
                · subst hjj; simp [hstep_mid j]
                · simp [hjj, hstep_mid j']
              · rw [List.filter_cons, List.consecutivePairs_cons_cons,
                  List.consecutivePairs_cons_cons, List.map_cons, List.map_cons,
                  List.sum_cons, List.sum_cons, ← hstep_cr]
                simp [patchCrossCost]
              · intro i' b' hmem
                rcases List.mem_cons.mp hmem with hEq | htl
                · cases hEq
                · exact hstep_cidx i' b' htl
              · rw [List.map_cons, List.sum_cons, List.consecutivePairs_cons_cons,
                  List.consecutivePairs_cons_cons, List.map_cons, List.map_cons,
                  List.sum_cons, List.sum_cons, ← hstep_br]
                simp [patchBridgeCost]

private theorem decodePatchSteps_head_piece0 {c : ℕ} (sideIn : Fin c → Bool)
    (l : List (PatchV c)) (hlen : 3 ≤ l.length) (hhd : l.head? = some PatchV.out)
    (h1 : l[1]'(by omega) = PatchV.mid ⟨0, Nat.succ_pos c⟩)
    (hne : decodePatchSteps sideIn l ≠ []) :
    (decodePatchSteps sideIn l).head hne = .piece ⟨0, Nat.succ_pos c⟩ false := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have ha : a = PatchV.out := by simpa using hhd
    have hb : b = PatchV.mid ⟨0, Nat.succ_pos c⟩ := by simpa using h1
    subst ha; subst hb; simp [decodePatchSteps, PatchStep.src]

private theorem decodePatchSteps_last_piece_c {c : ℕ} (sideIn : Fin c → Bool)
    (steps : List (PatchStep c)) (hne : steps ≠ [])
    (hhd : steps.head hne = .piece ⟨0, Nat.succ_pos c⟩ false)
    (hdst : (steps.getLast hne).dst sideIn = PatchV.out)
    (hcnt0 : (steps.filter fun st ↦ match st with
      | .piece j' _ => decide (j' = ⟨0, Nat.succ_pos c⟩) | _ => false).length = 1) :
    steps.getLast hne = .piece ⟨c, Nat.lt_succ_self c⟩ false := by
  cases hstL : steps.getLast hne with
  | sameSide _ _ _ => rw [hstL] at hdst; cases hdst
  | cross _ _ => rw [hstL] at hdst; cases hdst
  | piece j rev =>
    rw [hstL] at hdst
    cases rev with
    | false =>
      have hjc : j.val = c := by dsimp only [PatchStep.dst] at hdst; split_ifs at hdst; assumption
      congr 1; exact Fin.ext hjc
    | true =>
      have hj0 : j.val = 0 := by dsimp only [PatchStep.dst] at hdst; split_ifs at hdst; assumption
      have hj_eq : j = ⟨0, Nat.succ_pos c⟩ := Fin.ext hj0
      subst hj_eq; exfalso
      rcases steps with _ | ⟨s0, _ | ⟨s1, stl'⟩⟩
      · exact absurd rfl hne
      · have h1 : s0 = .piece ⟨0, Nat.succ_pos c⟩ false := by simpa using hhd
        have h2 : s0 = .piece ⟨0, Nat.succ_pos c⟩ true := by simpa using hstL
        rw [h1] at h2; cases h2
      · have hs0 : s0 = .piece ⟨0, Nat.succ_pos c⟩ false := by simpa using hhd
        have hsL_mem : .piece ⟨0, Nat.succ_pos c⟩ true ∈ s1 :: stl' :=
          (by simpa using hstL : (s1 :: stl').getLast (List.cons_ne_nil _ _) = _) ▸
            List.getLast_mem _
        rw [hs0, List.filter_cons] at hcnt0
        simp only [decide_true, ↓reduceIte, List.length_cons] at hcnt0
        have hm : .piece ⟨0, Nat.succ_pos c⟩ true ∈ (s1 :: stl').filter (fun st ↦ match st with
            | .piece j' _ => decide (j' = ⟨0, Nat.succ_pos c⟩) | _ => false) :=
          List.mem_filter.mpr ⟨hsL_mem, by simp⟩
        have := List.length_pos_of_mem hm; omega

/-- **1D Arora Segment Patching Lemma (`main.tex:507-510`)**:
Given `c ≥ 1` crossings at coordinates `y : Fin c → ℝ` inside `[lo, hi]` with incoming sides
`sideIn : Fin c → Bool`, there exists an endpoint-chaining sequence `steps : List (PatchStep c)`
starting with forward `piece 0`, ending with forward `piece c`, traversing every piece
`j : Fin (c + 1)` exactly once (possibly reversed), using exactly `2` `cross` transitions at
`Tuple.sort y ⟨0, hc⟩` (when `c` is even) or `1` `cross` transition at `Tuple.sort y ⟨c - 1, _⟩`
(when `c` is odd), and whose total `sameSide` bridge length is at most `6 * (hi - lo)`. -/
theorem arora_segment_patch {c : ℕ} (hc : 0 < c) {lo hi : ℝ} {y : Fin c → ℝ}
    (hy : ∀ i, lo ≤ y i ∧ y i ≤ hi) (sideIn : Fin c → Bool) :
    ∃ steps : List (PatchStep c),
      steps ≠ [] ∧
      (∀ (hne : steps ≠ []), steps.head hne = .piece ⟨0, Nat.succ_pos _⟩ false) ∧
      (∀ (hne : steps ≠ []), steps.getLast hne = .piece ⟨c, Nat.lt_succ_self _⟩ false) ∧
      (∀ (i : ℕ) (hi : i + 1 < steps.length),
        (steps[i]'(by omega)).dst sideIn = (steps[i + 1]'hi).src sideIn) ∧
      (∀ j : Fin (c + 1),
        (steps.filter fun st ↦ match st with
          | .piece j' _ => decide (j' = j) | _ => false).length = 1) ∧
      (steps.filter fun st ↦ match st with | .cross _ _ => true | _ => false).length =
        (if c % 2 = 0 then 2 else 1) ∧
      (∀ i b, .cross i b ∈ steps →
        i = if c % 2 = 0 then Tuple.sort y ⟨0, hc⟩ else Tuple.sort y ⟨c - 1, by omega⟩) ∧
      (steps.map fun st ↦ match st with
        | .sameSide _ i₁ i₂ => |y i₁ - y i₂|
        | _ => 0).sum ≤ 6 * (hi - lo) := by
  classical
  let π : Equiv.Perm (Fin c) := Tuple.sort y
  let H := patchH hc sideIn π
  let C0 : List (PatchV c) := eulerCircuit H PatchV.out
  have hC0 : IsEulerCircuit H PatchV.out C0 :=
    isEulerCircuit_eulerCircuit (patchH_even hc sideIn π) (fun e _ ↦ patchH_conn hc sideIn π e.1)
  have hdegH_out : degree (patchH hc sideIn π) PatchV.out = 2 := by
    rw [patchH_split, degree_append, patchDeg_piece_out hc sideIn,
      patchDeg_non_side hc π PatchV.out (fun _ _ ↦ by simp)]
  have hC0_len4 : 4 ≤ C0.length := by
    have h2 : H.length = C0.consecutivePairs.length := by
      have := hC0.perm.length_eq; simpa using this.symm
    have hH_ge4 : 4 ≤ H.length := by
      have hpl : (patchPieceEdges sideIn).length = 2 * (c + 1) := by
        simp [patchPieceEdges, List.length_flatMap, List.map_const', List.sum_replicate, mul_comm]
      have : (patchPieceEdges sideIn).length ≤ H.length := by simp [H, patchH, List.length_append]
      omega
    have hlen_cp : C0.consecutivePairs.length = C0.length - 1 := by
      have hgen : ∀ l : List (PatchV c), l.consecutivePairs.length = l.length - 1 := fun l ↦ by
        induction l with
        | nil => rfl
        | cons _ tl ih =>
          cases tl with | nil => rfl | cons _ _ => simp [List.consecutivePairs_cons_cons, ih]
      exact hgen C0
    omega
  have hC0_len : 3 ≤ C0.length := by omega
  have hC0_rev : IsEulerCircuit H PatchV.out C0.reverse :=
    ⟨by rw [List.head?_reverse]; exact hC0.getLast,
     by rw [List.getLast?_reverse]; exact hC0.head,
     (perm_reverse_consecutivePairs C0).trans hC0.perm⟩
  let C : List (PatchV c) :=
    if C0[1]'(by omega) = PatchV.mid ⟨0, Nat.succ_pos c⟩ then C0 else C0.reverse
  have hC : IsEulerCircuit H PatchV.out C := by dsimp only [C]; split_ifs <;> assumption
  have hC_len : 3 ≤ C.length := by dsimp only [C]; split_ifs <;> simpa using hC0_len
  have hC_deg : ∀ x : PatchV c, degree C.consecutivePairs x = degree H x :=
    fun x ↦ degree_eq_of_perm hC.perm x
  have hout_count : (C.filter fun x ↦ decide (x = PatchV.out)).length = 2 := by
    have hg := degree_consecutivePairs_formula C PatchV.out
    rw [hC_deg PatchV.out, show degree H PatchV.out = 2 from hdegH_out,
      ite_eq_left_iff.mpr fun h ↦ absurd hC.head h,
      ite_eq_left_iff.mpr fun h ↦ absurd hC.getLast h] at hg
    omega
  have hnot_out_interior : ∀ (i : ℕ) (hi1 : 0 < i) (hi2 : i + 1 < C.length),
      C[i]'(by omega) ≠ PatchV.out := by
    have hC0_out : C[0]'(by omega) = PatchV.out := by
      have := hC.head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have hClast_out : C[C.length - 1]'(by omega) = PatchV.out := by
      have := hC.getLast
      rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hC_len),
        List.getLast_eq_getElem] at this
      exact Option.some.inj this
    exact not_mem_interior_of_filter_eq_two C PatchV.out hC_len hC0_out hClast_out hout_count
  have hmid_count : ∀ j : Fin (c + 1), (C.filter fun x ↦ decide (x = PatchV.mid j)).length = 1 := by
    intro j
    have hg := degree_consecutivePairs_formula C (PatchV.mid j)
    have hdeg_j : degree C.consecutivePairs (PatchV.mid j) = 2 := by
      rw [hC_deg (PatchV.mid j)]
      change degree (patchH hc sideIn π) (PatchV.mid j) = 2
      rw [patchH_split, degree_append, patchDeg_piece_mid sideIn j,
        patchDeg_non_side hc π (PatchV.mid j) (fun _ _ ↦ by simp)]
    have hhd_ne : C.head? ≠ some (PatchV.mid j) := by rw [hC.head]; simp
    have hgl_ne : C.getLast? ≠ some (PatchV.mid j) := by rw [hC.getLast]; simp
    rw [hdeg_j, ite_eq_right_iff.mpr fun h ↦ absurd h hhd_ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgl_ne] at hg
    omega
  have hC1 : C[1]'(by omega) = PatchV.mid ⟨0, Nat.succ_pos c⟩ := by
    dsimp only [C]
    split_ifs with h0
    · exact h0
    · have h0_c := (patchH_second_mid hc sideIn π hC0 hC0_len).resolve_left h0
      rcases patchH_second_mid hc sideIn π hC0_rev (by simpa using hC0_len) with hr0 | hrc
      · exact hr0
      · exfalso
        have hC0_pen : C0[C0.length - 2]'(by omega) = PatchV.mid ⟨c, Nat.lt_succ_self c⟩ := by
          rw [List.getElem_reverse] at hrc
          simpa [show C0.length - 1 - 1 = C0.length - 2 by omega] using hrc
        have hcnt_c : (C0.filter fun x ↦ decide (x = PatchV.mid ⟨c, Nat.lt_succ_self c⟩)).length =
            1 := by
          have h1 := hmid_count ⟨c, Nat.lt_succ_self c⟩
          dsimp only [C] at h1
          rwa [ite_eq_right_iff.mpr fun h ↦ absurd h h0, List.filter_reverse,
            List.length_reverse] at h1
        have htwo := two_le_filter_of_distinct_indices C0 (PatchV.mid ⟨c, Nat.lt_succ_self c⟩)
          (i := 1) (j := C0.length - 2) (by omega) (by omega) h0_c hC0_pen
        omega
  have hmem_H_of_cp : ∀ e ∈ C.consecutivePairs,
      e ∈ patchH hc sideIn π ∨ e.swap ∈ patchH hc sideIn π := by
    intro e he
    obtain ⟨e', he'H, heq⟩ := List.mem_map.mp (hC.perm.mem_iff.mp (List.mem_map.mpr ⟨e, he, rfl⟩))
    rw [undirected, undirected, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ((Prod.ext h1 h2) ▸ he'H)
    · exact Or.inr ((show e' = e.swap from Prod.ext h1 h2) ▸ he'H)
  obtain ⟨hne_st, _, hdst_st, hch_st, hmid_st, hcr_st, hcidx_st, hbr_st⟩ :=
    patchH_decode_spec hc y sideIn π C.length C rfl (by omega)
      (fun x hx j ↦ by rw [hC.head] at hx; injection hx with h; subst h; simp)
      hC.getLast hnot_out_interior hmem_H_of_cp (patchH_mid_surround hc sideIn π hC)
  have hhd_piece0 : ∀ (hne : decodePatchSteps sideIn C ≠ []),
      (decodePatchSteps sideIn C).head hne = .piece ⟨0, Nat.succ_pos c⟩ false :=
    decodePatchSteps_head_piece0 sideIn C hC_len hC.head hC1
  have hC_bridge_sum : (C.consecutivePairs.map fun e ↦ patchBridgeCost y e.1 e.2).sum ≤
      6 * (hi - lo) :=
    (sum_map_consecutivePairs_eq (patchBridgeCost_symm y) hC).trans_le
      (patchH_bridge_cost_le hc hy sideIn)
  have hC_cross_eq : (C.consecutivePairs.map fun e ↦ patchCrossCost e.1 e.2).sum =
      if c % 2 = 0 then (2 : ℝ) else 1 :=
    (sum_map_consecutivePairs_eq patchCrossCost_symm hC).trans (patchH_cross_cost_eq hc sideIn π)
  refine ⟨decodePatchSteps sideIn C, hne_st, hhd_piece0,
    fun hne ↦ decodePatchSteps_last_piece_c sideIn (decodePatchSteps sideIn C) hne
      (hhd_piece0 hne) (hdst_st hne) ((hmid_st ⟨0, Nat.succ_pos c⟩).trans (hmid_count _)),
    hch_st, fun j ↦ (hmid_st j).trans (hmid_count j), ?_, hcidx_st,
    hbr_st.trans_le hC_bridge_sum⟩
  have hreal : (((decodePatchSteps sideIn C).filter fun st ↦
      match st with | .cross _ _ => true | _ => false).length : ℝ) =
      if c % 2 = 0 then (2 : ℝ) else 1 := hcr_st.trans hC_cross_eq
  split_ifs at hreal ⊢ <;> exact_mod_cast hreal

end AroraPatching

end Papers.arxiv_2107_10454

end
