module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bulteau, Michael R. Fellows,
   Christian Komusiewicz, Frances Rosamond, "Parameterized String Equations", arXiv:2104.14171,
   https://arxiv.org/abs/2104.14171. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14171.CliqueHelpers
public import PaperLib.Computability.ParameterizedComplexity.MulticoloredClique

import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.Infix

/-!
# Section 5 (Part II): Duplicate-Free Size-3 Equations — Theorem 9 (`arXiv:2104.14171`, §5)

Formalization of **Theorem 9 (`prop:W-hard-size3`)**: `StringEquations` with duplicate-free
equations of size `c = 3` (`∀ eq ∈ sys.equations, eq.blocks.length = 3`, hence `maxEqSize = 3`) is
`W[1]`-hard for parameter `r` (`numEquations`), and hence also for parameter `k` (`numBlocks`),
via a polynomial-time parameterized reduction from `PaperLib.Complexity.MulticoloredClique`.

Note: we use the `x`-separator in `T_{1,i} = x ∏_{v ∈ V_i} (v x)` matching Figure 6
(`fig:W-hard-size3`, `main.tex:570`), fixing the typographical `y` in `main.tex:603`.
-/

public section

namespace Papers.arxiv_2104_14171

open Cslib Cslib.Complexity PaperLib.Complexity Turing.MultiTapeTM
open scoped List

/-- Fixed satisfiable duplicate-free size-3 instance. -/
@[expose] def yesSize3 : StringEquationsSystem :=
  ⟨[⟨[0, 1, 2], [0, 1, 2]⟩]⟩

/-- Fixed unsatisfiable duplicate-free size-3 instance (the same blocks `[0, 1, 2]` cannot evaluate
to both `[0, 1, 2]` and `[0, 2, 1]`). -/
@[expose] def noSize3 : StringEquationsSystem :=
  ⟨[⟨[0, 1, 2], [0, 1, 2]⟩, ⟨[0, 2, 1], [0, 1, 2]⟩]⟩

/-- Directed adjacency pairs `(u, v)` of indices in `0 .. G.distinctVertices.length - 1` such that
`G.distinctVertices[u]` and `G.distinctVertices[v]` are adjacent in `G`. -/
@[expose] def directedAdjIndices (G : Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let n := vs.length
  (List.range n).flatMap fun u ↦
    ((List.range n).filter fun v ↦ G.adjBool (vs.getD u 0) (vs.getD v 0)).map fun v ↦ (u, v)

/-- Vertex indices in `0 .. G.distinctVertices.length - 1` belonging to color class `part`. -/
@[expose] def colorPartIndices (G : Graph) (part : List ℕ) : List ℕ :=
  let vs := G.distinctVertices
  (List.range vs.length).filter fun u ↦ decide (vs.getD u 0 ∈ part)

/-- Target string `T_{1,i} = x ∏_{u ∈ V_i} (u x)` (Figure 6, `main.tex:570`). -/
@[expose] def mkT1 (sx : ℕ) (partIdx : List ℕ) : List ℕ :=
  [sx] ++ partIdx.flatMap fun u ↦ [u, sx]

/-- Edge-enumeration target string `s ∏_{(u,v) ∈ E} (u v s)`. -/
@[expose] def mkTEdge (sep : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  [sep] ++ es.flatMap fun e ↦ [e.1, e.2, sep]

/-- Vertex-choice block `X_i` ID for Theorem 9 (`c = 3`, duplicate-free). -/
@[expose] def idX9 (i : ℕ) : ℕ := i

/-- Edge-choice block `E_{pIdx}` ID for Theorem 9. -/
@[expose] def idE9 (κ pIdx : ℕ) : ℕ := κ + 3 * pIdx

/-- Left edge-alignment block `A_{pIdx}` ID for Theorem 9. -/
@[expose] def idA9 (κ pIdx : ℕ) : ℕ := κ + 3 * pIdx + 1

/-- Right edge-alignment block `B_{pIdx}` ID for Theorem 9. -/
@[expose] def idB9 (κ pIdx : ℕ) : ℕ := κ + 3 * pIdx + 2

/-- Left joker block in vertex equation `i` for Theorem 9. -/
@[expose] def idJ1L9 (κ pLen i : ℕ) : ℕ := κ + 3 * pLen + 2 * i

/-- Right joker block in vertex equation `i` for Theorem 9. -/
@[expose] def idJ1R9 (κ pLen i : ℕ) : ℕ := κ + 3 * pLen + 2 * i + 1

/-- Left joker block in edge-selection equation `pIdx` for Theorem 9. -/
@[expose] def idJ2L9 (κ pLen pIdx : ℕ) : ℕ := 3 * κ + 3 * pLen + 4 * pIdx

/-- Right joker block in edge-selection equation `pIdx` for Theorem 9. -/
@[expose] def idJ2R9 (κ pLen pIdx : ℕ) : ℕ := 3 * κ + 3 * pLen + 4 * pIdx + 1

/-- Right joker block in left-endpoint matching equation `pIdx` for Theorem 9. -/
@[expose] def idJ4R9 (κ pLen pIdx : ℕ) : ℕ := 3 * κ + 3 * pLen + 4 * pIdx + 2

/-- Left joker block in right-endpoint matching equation `pIdx` for Theorem 9. -/
@[expose] def idJ5L9 (κ pLen pIdx : ℕ) : ℕ := 3 * κ + 3 * pLen + 4 * pIdx + 3

/-- Reduction from `MulticoloredClique` to duplicate-free size-3 `StringEquations`
(`arXiv:2104.14171`, Theorem 9 / `prop:W-hard-size3`). -/
@[expose] def mcToSize3 (x : MulticoloredCliqueInstance) : StringEquationsSystem :=
  let κ := x.parts.length
  let n := x.graph.distinctVertices.length
  let es := directedAdjIndices x.graph
  if !x.isKPartiteBool || x.parts.any (fun p ↦ decide (p.length = 0)) then
    noSize3
  else if decide (κ ≤ 1) then
    yesSize3
  else if decide (es.length = 0) then
    noSize3
  else
    let ps := orderedPairs κ
    let pLen := ps.length
    let sx := n
    let sy := n + 1
    let sz := n + 2
    let t2 := mkTEdge sy es
    let t3 := mkTEdge sz es
    let eqs1 : List StringEquation := (List.range κ).map fun i ↦
      ⟨mkT1 sx (colorPartIndices x.graph (x.parts.getD i [])),
        [idJ1L9 κ pLen i, idX9 i, idJ1R9 κ pLen i]⟩
    let eqs2 : List StringEquation := ps.zipIdx.flatMap fun (p, pIdx) ↦
      [⟨t2, [idJ2L9 κ pLen pIdx, idE9 κ pIdx, idJ2R9 κ pLen pIdx]⟩,
       ⟨t3, [idA9 κ pIdx, idE9 κ pIdx, idB9 κ pIdx]⟩,
       ⟨t3, [idA9 κ pIdx, idX9 p.1, idJ4R9 κ pLen pIdx]⟩,
       ⟨t3, [idJ5L9 κ pLen pIdx, idX9 p.2, idB9 κ pIdx]⟩]
    ⟨eqs1 ++ eqs2⟩

private theorem mem_directedAdjIndices_iff {G : Graph} {e : ℕ × ℕ} :
    e ∈ directedAdjIndices G ↔
      e.1 < G.distinctVertices.length ∧ e.2 < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD e.1 0) (G.distinctVertices.getD e.2 0) := by
  simp only [directedAdjIndices, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩; exact ⟨hu, hv, hadj⟩
  · rintro ⟨h1, h2, hadj⟩; exact ⟨e.1, h1, e.2, ⟨h2, hadj⟩, rfl⟩

private theorem mem_colorPartIndices_iff {G : Graph} {part : List ℕ} {u : ℕ} :
    u ∈ colorPartIndices G part ↔
      u < G.distinctVertices.length ∧ G.distinctVertices.getD u 0 ∈ part := by
  simp [colorPartIndices]

private theorem mkT1_infix_len_le_one {sx : ℕ} {us w : List ℕ}
    (hus : ∀ u ∈ us, u < sx) (hinf : w <:+: mkT1 sx us) (hw : ∀ a ∈ w, a < sx) :
    w.length ≤ 1 := by
  have haux : ∀ l : List ℕ, (∀ u ∈ l, u < sx) →
      ∀ {w : List ℕ}, w <:+: sx :: l.flatMap (fun u ↦ [u, sx]) →
        (∀ a ∈ w, a < sx) → w.length ≤ 1 := by
    intro l
    induction l with
    | nil =>
      intro _ w ⟨pre, suf, heq⟩ hw'
      cases w with
      | nil => simp
      | cons a as =>
        have ha : a ∈ [sx] := by
          have hm : a ∈ pre ++ a :: as ++ suf := by simp
          rw [heq] at hm; simpa using hm
        simp only [List.mem_singleton] at ha
        have := hw' a List.mem_cons_self; omega
    | cons u rest ih =>
      intro hl w ⟨pre, suf, heq⟩ hw'
      rw [List.flatMap_cons] at heq
      cases pre with
      | nil =>
        cases w with
        | nil => simp
        | cons a as =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          have := hw' a List.mem_cons_self; omega
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        have heq' : pre' ++ (w ++ suf) = u :: sx :: rest.flatMap (fun v ↦ [v, sx]) := by
          simpa [List.append_assoc] using heq.2
        cases pre' with
        | nil =>
          cases w with
          | nil => simp
          | cons a as =>
            cases as with
            | nil => simp
            | cons b bs =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq'
              have := hw' b (List.mem_cons_of_mem _ List.mem_cons_self); omega
        | cons p1 pre'' =>
          simp only [List.cons_append, List.cons.injEq] at heq'
          exact ih (fun v hv ↦ hl v (List.mem_cons_of_mem _ hv))
            ⟨pre'', suf, by simpa [List.append_assoc] using heq'.2⟩ hw'
  exact haux us hus hinf hw

private theorem mkTEdge_infix_lt_sep {sep : ℕ} {es : List (ℕ × ℕ)} {w : List ℕ}
    (hes : ∀ e ∈ es, e.1 < sep ∧ e.2 < sep)
    (hinf : w <:+: mkTEdge sep es) (hw : ∀ a ∈ w, a < sep) :
    w.length ≤ 2 ∧ (∀ a b, w = [a, b] → (a, b) ∈ es) := by
  have haux : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e.1 < sep ∧ e.2 < sep) →
      ∀ {w : List ℕ}, w <:+: sep :: l.flatMap (fun e ↦ [e.1, e.2, sep]) →
        (∀ a ∈ w, a < sep) → w.length ≤ 2 ∧ (∀ a b, w = [a, b] → (a, b) ∈ l) := by
    intro l
    induction l with
    | nil =>
      intro _ w ⟨pre, suf, heq⟩ hw'
      cases w with
      | nil => exact ⟨by simp, fun _ _ h ↦ by simp at h⟩
      | cons a as =>
        have ha : a ∈ [sep] := by
          have hm : a ∈ pre ++ a :: as ++ suf := by simp
          rw [heq] at hm; simpa using hm
        simp only [List.mem_singleton] at ha
        have := hw' a List.mem_cons_self; omega
    | cons e rest ih =>
      intro hl w ⟨pre, suf, heq⟩ hw'
      rw [List.flatMap_cons] at heq
      cases pre with
      | nil =>
        cases w with
        | nil => exact ⟨by simp, fun _ _ h ↦ by simp at h⟩
        | cons a as =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          have := hw' a List.mem_cons_self; omega
      | cons p0 pre' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        have heq' : pre' ++ (w ++ suf) =
          e.1 :: e.2 :: sep :: rest.flatMap (fun f ↦ [f.1, f.2, sep]) := by
          simpa [List.append_assoc] using heq.2
        cases pre' with
        | nil =>
          cases w with
          | nil => exact ⟨by simp, fun _ _ h ↦ by simp at h⟩
          | cons a as =>
            cases as with
            | nil => exact ⟨by simp, fun _ _ h ↦ by simp at h⟩
            | cons b bs =>
              cases bs with
              | nil =>
                simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq'
                refine ⟨by simp, fun a' b' hab ↦ ?_⟩
                simp only [List.cons.injEq, and_true] at hab
                rcases hab with ⟨rfl, rfl⟩
                have : (a, b) = e := Prod.ext heq'.1 heq'.2.1
                rw [this]; exact List.mem_cons_self
              | cons c cs =>
                simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq'
                have := hw' c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                omega
        | cons p1 pre'' =>
          cases pre'' with
          | nil =>
            cases w with
            | nil => exact ⟨by simp, fun _ _ h ↦ by simp at h⟩
            | cons a as =>
              cases as with
              | nil => exact ⟨by simp, fun _ _ h ↦ by simp at h⟩
              | cons b bs =>
                simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq'
                have := hw' b (List.mem_cons_of_mem _ List.mem_cons_self); omega
          | cons p2 pre''' =>
            simp only [List.cons_append, List.cons.injEq] at heq'
            obtain ⟨hlen, hmem⟩ := ih (fun f hf ↦ hl f (List.mem_cons_of_mem _ hf))
              ⟨pre''', suf, by simpa [List.append_assoc] using heq'.2.2⟩ hw'
            exact ⟨hlen, fun a b hab ↦ List.mem_cons_of_mem _ (hmem a b hab)⟩
  exact haux es hes hinf hw

/-- Structural invariants of `mcToSize3`: duplicate-free, every equation has exact size `3`
(so `maxEqSize = 3`), and `numEquations ≤ 4κ² + κ + 2`. -/
theorem mcToSize3_props (x : MulticoloredCliqueInstance) :
    (mcToSize3 x).IsDuplicateFree ∧
    (mcToSize3 x).maxEqSize = 3 ∧
    (∀ eq ∈ (mcToSize3 x).equations, eq.blocks.length = 3) ∧
    (mcToSize3 x).numEquations ≤ 4 * x.parts.length * x.parts.length + x.parts.length + 2 := by
  dsimp only [mcToSize3]
  split_ifs with h1 h2 h3
  · exact ⟨by simp [noSize3, StringEquationsSystem.isDuplicateFree_iff,
      StringEquation.isDuplicateFree_iff],
      by decide, by simp [noSize3], by simp [noSize3, StringEquationsSystem.numEquations_eq]⟩
  · exact ⟨by simp [yesSize3, StringEquationsSystem.isDuplicateFree_iff,
      StringEquation.isDuplicateFree_iff],
      by decide, by simp [yesSize3], by simp [yesSize3, StringEquationsSystem.numEquations_eq]⟩
  · exact ⟨by simp [noSize3, StringEquationsSystem.isDuplicateFree_iff,
      StringEquation.isDuplicateFree_iff],
      by decide, by simp [noSize3], by simp [noSize3, StringEquationsSystem.numEquations_eq]⟩
  · simp only [decide_eq_true_eq] at h2 h3
    set κ := x.parts.length
    set ps := orderedPairs κ
    set pLen := ps.length
    have hκ_ge2 : 2 ≤ κ := by omega
    have hall3 : ∀ eq ∈ ((List.range κ).map fun i ↦
        StringEquation.mk (mkT1 x.graph.distinctVertices.length
          (colorPartIndices x.graph (x.parts.getD i [])))
          [idJ1L9 κ pLen i, idX9 i, idJ1R9 κ pLen i]) ++
        (ps.zipIdx.flatMap fun (p, pIdx) ↦
          [⟨mkTEdge (x.graph.distinctVertices.length + 1) (directedAdjIndices x.graph),
              [idJ2L9 κ pLen pIdx, idE9 κ pIdx, idJ2R9 κ pLen pIdx]⟩,
           ⟨mkTEdge (x.graph.distinctVertices.length + 2) (directedAdjIndices x.graph),
              [idA9 κ pIdx, idE9 κ pIdx, idB9 κ pIdx]⟩,
           ⟨mkTEdge (x.graph.distinctVertices.length + 2) (directedAdjIndices x.graph),
              [idA9 κ pIdx, idX9 p.1, idJ4R9 κ pLen pIdx]⟩,
           ⟨mkTEdge (x.graph.distinctVertices.length + 2) (directedAdjIndices x.graph),
              [idJ5L9 κ pLen pIdx, idX9 p.2, idB9 κ pIdx]⟩]),
        eq.blocks.length = 3 := by
      intro eq heq
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at heq
      rcases heq with ⟨i, _, rfl⟩ | ⟨⟨p, pIdx⟩, _, hm⟩
      · rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> rfl
    have hdup : ∀ eq ∈ ((List.range κ).map fun i ↦
        StringEquation.mk (mkT1 x.graph.distinctVertices.length
          (colorPartIndices x.graph (x.parts.getD i [])))
          [idJ1L9 κ pLen i, idX9 i, idJ1R9 κ pLen i]) ++
        (ps.zipIdx.flatMap fun (p, pIdx) ↦
          [⟨mkTEdge (x.graph.distinctVertices.length + 1) (directedAdjIndices x.graph),
              [idJ2L9 κ pLen pIdx, idE9 κ pIdx, idJ2R9 κ pLen pIdx]⟩,
           ⟨mkTEdge (x.graph.distinctVertices.length + 2) (directedAdjIndices x.graph),
              [idA9 κ pIdx, idE9 κ pIdx, idB9 κ pIdx]⟩,
           ⟨mkTEdge (x.graph.distinctVertices.length + 2) (directedAdjIndices x.graph),
              [idA9 κ pIdx, idX9 p.1, idJ4R9 κ pLen pIdx]⟩,
           ⟨mkTEdge (x.graph.distinctVertices.length + 2) (directedAdjIndices x.graph),
              [idJ5L9 κ pLen pIdx, idX9 p.2, idB9 κ pIdx]⟩]),
        eq.IsDuplicateFree := by
      intro eq heq
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at heq
      rcases heq with ⟨i, hi, rfl⟩ | ⟨⟨p, pIdx⟩, hmem, hm⟩
      · simp only [StringEquation.isDuplicateFree_iff, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true,
          idJ1L9, idX9, idJ1R9]
        omega
      · obtain ⟨hp1, hp2, _⟩ := mem_orderedPairs_iff.1 (mem_of_mem_zipIdx hmem)
        dsimp only at hp1 hp2
        have hpIdx_lt : pIdx < pLen := by
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
          simp only [List.length_zipIdx] at hk
          simp only [List.getElem_zipIdx, Nat.zero_add] at hget
          rw [← (Prod.mk.inj hget).2]; exact hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;>
          (simp only [StringEquation.isDuplicateFree_iff, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true,
            idJ2L9, idE9, idJ2R9, idA9, idB9, idX9, idJ4R9, idJ5L9]; omega)
    have hmax3 : ∀ eqs : List StringEquation, eqs ≠ [] → (∀ eq ∈ eqs, eq.blocks.length = 3) →
        (eqs.map fun eq ↦ eq.blocks.length).foldl max 0 = 3 := by
      intro eqs hne hall
      have hmap : (eqs.map fun eq ↦ eq.blocks.length) = List.replicate eqs.length 3 :=
        List.ext_getElem (by simp) fun i hi _ ↦ by
          simp only [List.length_map] at hi
          simp [hall _ (List.getElem_mem hi)]
      rw [hmap]
      have haux : ∀ m : ℕ, 0 < m → (List.replicate m 3).foldl max 0 = 3 := by
        intro m hm
        cases m with
        | zero => omega
        | succ m' =>
          simp only [List.replicate_succ, List.foldl_cons, Nat.zero_max]
          clear hm
          induction m' with
          | zero => rfl
          | succ k ih => simpa [List.replicate_succ, List.foldl_cons] using ih
      exact haux eqs.length (List.length_pos_iff_ne_nil.2 hne)
    refine ⟨hdup, ?_, hall3, ?_⟩
    · refine hmax3 _ ?_ hall3
      intro hnil
      have := congrArg List.length hnil
      simp at this; omega
    · simp only [StringEquationsSystem.numEquations_eq, List.length_append, List.length_map,
        List.length_range, List.length_flatMap]
      have hmap4 : (ps.zipIdx.map fun (p, pIdx) ↦
          ([StringEquation.mk (mkTEdge (x.graph.distinctVertices.length + 1)
              (directedAdjIndices x.graph))
              [idJ2L9 κ pLen pIdx, idE9 κ pIdx, idJ2R9 κ pLen pIdx],
           ⟨mkTEdge (x.graph.distinctVertices.length + 2) (directedAdjIndices x.graph),
              [idA9 κ pIdx, idE9 κ pIdx, idB9 κ pIdx]⟩,
           ⟨mkTEdge (x.graph.distinctVertices.length + 2) (directedAdjIndices x.graph),
              [idA9 κ pIdx, idX9 p.1, idJ4R9 κ pLen pIdx]⟩,
           ⟨mkTEdge (x.graph.distinctVertices.length + 2) (directedAdjIndices x.graph),
              [idJ5L9 κ pLen pIdx, idX9 p.2, idB9 κ pIdx]⟩]).length) =
          List.replicate ps.length 4 := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      rw [hmap4, List.sum_replicate, smul_eq_mul]
      have hps := length_orderedPairs_le κ
      nlinarith

/-- Exact reduction correctness: `x ∈ MulticoloredClique ↔ mcToSize3 x ∈ StringEquations`. -/
theorem mcToSize3_mem_iff (x : MulticoloredCliqueInstance) :
    x ∈ MulticoloredClique ↔ mcToSize3 x ∈ StringEquations := by
  have hno : noSize3 ∉ StringEquations := by
    rintro ⟨_, σ, _, hsat⟩
    have h1 := hsat ⟨[0, 1, 2], [0, 1, 2]⟩ List.mem_cons_self
    have h2 := hsat ⟨[0, 2, 1], [0, 1, 2]⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [satisfiesEquation_iff] at h1 h2
    rw [h1] at h2; simp at h2
  have hyes : yesSize3 ∈ StringEquations := by
    refine ⟨by simp [yesSize3, StringEquationsSystem.wellFormed_iff, StringEquation.wellFormed_iff],
      fun b ↦ [b], fun _ _ ↦ by simp, fun eq heq ↦ ?_⟩
    simp only [yesSize3, List.mem_cons, List.not_mem_nil, or_false] at heq
    subst heq; rfl
  dsimp only [mcToSize3]
  by_cases hbad1 : (!x.isKPartiteBool || x.parts.any fun p ↦ decide (p.length = 0)) = true
  · simp only [hbad1, ↓reduceIte]
    refine ⟨fun hx ↦ ?_, fun h ↦ absurd h hno⟩
    exfalso
    rw [mem_MulticoloredClique_iff_exists_choice] at hx
    obtain ⟨hkp, S, hSlen, hSmem, _⟩ := hx
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at hbad1
    rcases hbad1 with hnot | ⟨p, hp_mem, hp_len⟩
    · exact Bool.noConfusion (hnot.symm.trans (x.isKPartiteBool_eq_true_iff.2 hkp))
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp_mem
      have hmem := hSmem i hi
      have := List.length_pos_of_mem hmem; omega
  · simp only [hbad1, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq, not_or,
      not_exists, not_and] at hbad1
    have hkp : x.IsKPartite := x.isKPartiteBool_eq_true_iff.1 (by
      cases h : x.isKPartiteBool
      · exact absurd h hbad1.1
      · rfl)
    have hparts_ne : ∀ p ∈ x.parts, p ≠ [] := fun p hp hnil ↦
      hbad1.2 p hp (by simp [hnil])
    set κ := x.parts.length
    set vs := x.graph.distinctVertices
    set n := vs.length
    set es := directedAdjIndices x.graph
    by_cases hκ1 : κ ≤ 1
    · simp only [hκ1, decide_true, ↓reduceIte]
      refine ⟨fun _ ↦ hyes, fun _ ↦ ?_⟩
      rw [mem_MulticoloredClique_iff_exists_choice]
      refine ⟨hkp, ?_⟩
      cases hκ0 : x.parts with
      | nil => exact ⟨[], rfl, fun i hi ↦ by simp at hi, fun i j hi hj _ ↦ by simp at hi⟩
      | cons p0 rest =>
        have hrest : rest = [] := by
          have := congrArg List.length hκ0; dsimp only [κ] at hκ1; simp at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hrest
        rcases hp0 : p0 with _ | ⟨v0, _⟩
        · exact absurd hp0 (hparts_ne p0 (by simp [hκ0]))
        · refine ⟨[v0], by simp, ?_, fun i j hi hj hij ↦ by simp at hi hj; omega⟩
          intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; simp
    · simp only [hκ1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hes0 : es.length = 0
      · simp only [hes0, decide_true, ↓reduceIte]
        refine ⟨fun hx ↦ ?_, fun h ↦ absurd h hno⟩
        exfalso
        rw [mem_MulticoloredClique_iff_exists_choice] at hx
        obtain ⟨_, S, hSlen, hSmem, hSadj⟩ := hx
        have h01_adj : x.graph.toSimpleGraph.Adj (S[0]'(by omega)) (S[1]'(by omega)) :=
          hSadj 0 1 (by omega) (by omega) (by omega)
        have h0_mem : S[0]'(by omega) ∈ x.graph.distinctVertices :=
          Graph.mem_distinctVertices.2
            (hkp.mem_vertices_of_mem_parts (List.getElem_mem (by omega)) (hSmem 0 (by omega)))
        have h1_mem : S[1]'(by omega) ∈ x.graph.distinctVertices :=
          Graph.mem_distinctVertices.2
            (hkp.mem_vertices_of_mem_parts (List.getElem_mem (by omega)) (hSmem 1 (by omega)))
        obtain ⟨u0, hu0, hget0⟩ := List.getElem_of_mem h0_mem
        obtain ⟨u1, hu1, hget1⟩ := List.getElem_of_mem h1_mem
        have he_mem : (u0, u1) ∈ es := mem_directedAdjIndices_iff.2 ⟨hu0, hu1, by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu0,
            List.getElem?_eq_getElem hu1, Option.getD_some, hget0, hget1]
          exact h01_adj⟩
        have := List.length_pos_of_mem he_mem; omega
      · simp only [hes0, decide_false, Bool.false_eq_true, ↓reduceIte]
        set ps := orderedPairs κ
        set pLen := ps.length
        set sx := n
        set sy := n + 1
        set sz := n + 2
        set t2 := mkTEdge sy es
        set t3 := mkTEdge sz es
        set eqs1 : List StringEquation := (List.range κ).map fun i ↦
          ⟨mkT1 sx (colorPartIndices x.graph (x.parts.getD i [])),
            [idJ1L9 κ pLen i, idX9 i, idJ1R9 κ pLen i]⟩
        set eqs2 : List StringEquation := ps.zipIdx.flatMap fun (p, pIdx) ↦
          [⟨t2, [idJ2L9 κ pLen pIdx, idE9 κ pIdx, idJ2R9 κ pLen pIdx]⟩,
           ⟨t3, [idA9 κ pIdx, idE9 κ pIdx, idB9 κ pIdx]⟩,
           ⟨t3, [idA9 κ pIdx, idX9 p.1, idJ4R9 κ pLen pIdx]⟩,
           ⟨t3, [idJ5L9 κ pLen pIdx, idX9 p.2, idB9 κ pIdx]⟩]
        rw [mem_MulticoloredClique_iff_exists_choice]
        constructor
        · rintro ⟨_, S, hSlen, hSmem, hSadj⟩
          -- For each `i < κ`, find the index `u i < n` of `S[i]` in `vs`
          have hex_u : ∀ i < κ, ∃ u < n, vs.getD u 0 = S.getD i 0 ∧
              u ∈ colorPartIndices x.graph (x.parts.getD i []) := by
            intro i hi
            have hv_mem : S[i]'(hSlen.symm ▸ hi) ∈ vs :=
              Graph.mem_distinctVertices.2
                (hkp.mem_vertices_of_mem_parts (List.getElem_mem hi) (hSmem i hi))
            obtain ⟨u, hu, hget⟩ := List.getElem_of_mem hv_mem
            have hgetD : vs.getD u 0 = S.getD i 0 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
                List.getElem?_eq_getElem (show i < S.length by omega), hget]
            refine ⟨u, hu, hgetD, mem_colorPartIndices_iff.2 ⟨hu, ?_⟩⟩
            have hSmem' : S[i]'(by omega) ∈ x.parts[i]'hi := hSmem i hi
            change vs.getD u 0 ∈ x.parts.getD i []
            rw [hgetD]
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
              List.getElem?_eq_getElem (show i < S.length by omega)] using hSmem'
          classical
          choose! u hu_lt hu_get hu_part using hex_u
          -- Extract non-empty prefix/suffix splits of `T1 i`, `t2`, `t3`
          have hsplit1 : ∀ i < κ, ∃ pre suf : List ℕ, pre ≠ [] ∧ suf ≠ [] ∧
              mkT1 sx (colorPartIndices x.graph (x.parts.getD i [])) = pre ++ [u i] ++ suf := by
            intro i hi
            obtain ⟨a, b, hab⟩ := List.append_of_mem (hu_part i hi)
            refine ⟨[sx] ++ a.flatMap (fun w ↦ [w, sx]), [sx] ++ b.flatMap (fun w ↦ [w, sx]),
              by simp, by simp, ?_⟩
            rw [mkT1, hab]
            simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
          have hedge_mem : ∀ pIdx < pLen,
              (u (ps.getD pIdx (0, 0)).1, u (ps.getD pIdx (0, 0)).2) ∈ es := by
            intro pIdx hpIdx
            have hp_mem : ps[pIdx]'(by exact hpIdx) ∈ ps := List.getElem_mem hpIdx
            obtain ⟨h1, h2, h12⟩ := mem_orderedPairs_iff.1 hp_mem
            have hgetP : ps.getD pIdx (0, 0) = ps[pIdx]'hpIdx := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpIdx]
            rw [hgetP]
            have h1' : ps[pIdx].1 < κ := h1
            have h2' : ps[pIdx].2 < κ := h2
            refine mem_directedAdjIndices_iff.2 ⟨hu_lt _ h1', hu_lt _ h2', ?_⟩
            rw [hu_get _ h1', hu_get _ h2']
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show ps[pIdx].1 < S.length by omega),
              List.getElem?_eq_getElem (show ps[pIdx].2 < S.length by omega), Option.getD_some]
            exact hSadj _ _ (by omega) (by omega) h12
          have hsplitE : ∀ (sep : ℕ) (pIdx : ℕ), pIdx < pLen →
              ∃ pre suf : List ℕ, pre ≠ [] ∧ suf ≠ [] ∧
                mkTEdge sep es =
                  pre ++ [u (ps.getD pIdx (0, 0)).1, u (ps.getD pIdx (0, 0)).2] ++ suf := by
            intro sep pIdx hpIdx
            obtain ⟨a, b, hab⟩ := List.append_of_mem (hedge_mem pIdx hpIdx)
            refine ⟨[sep] ++ a.flatMap (fun e ↦ [e.1, e.2, sep]),
              [sep] ++ b.flatMap (fun e ↦ [e.1, e.2, sep]), by simp, by simp, ?_⟩
            simp [mkTEdge, hab, List.flatMap_append, List.flatMap_cons, List.append_assoc]
          choose! pre1 suf1 hpre1_ne hsuf1_ne hT1_eq using hsplit1
          choose! pre2 suf2 hpre2_ne hsuf2_ne hT2_eq using (hsplitE sy)
          choose! pre3 suf3 hpre3_ne hsuf3_ne hT3_eq using (hsplitE sz)
          let σ : ℕ → List ℕ := fun b ↦
            if b < κ then [u b]
            else if b < κ + 3 * pLen then
              let d := b - κ
              let pIdx := d / 3
              if d % 3 = 0 then [u (ps.getD pIdx (0, 0)).1, u (ps.getD pIdx (0, 0)).2]
              else if d % 3 = 1 then pre3 pIdx
              else suf3 pIdx
            else if b < 3 * κ + 3 * pLen then
              let d := b - (κ + 3 * pLen)
              if d % 2 = 0 then pre1 (d / 2) else suf1 (d / 2)
            else
              let d := b - (3 * κ + 3 * pLen)
              let pIdx := d / 4
              if d % 4 = 0 then pre2 pIdx
              else if d % 4 = 1 then suf2 pIdx
              else if d % 4 = 2 then [u (ps.getD pIdx (0, 0)).2] ++ suf3 pIdx
              else pre3 pIdx ++ [u (ps.getD pIdx (0, 0)).1]
          have hσ_X : ∀ i < κ, σ (idX9 i) = [u i] := fun i hi ↦ by simp [σ, idX9, hi]
          have hσ_E : ∀ pIdx < pLen,
              σ (idE9 κ pIdx) = [u (ps.getD pIdx (0, 0)).1, u (ps.getD pIdx (0, 0)).2] := by
            intro pIdx hpIdx
            have h1 : (3 * pIdx) / 3 = pIdx := by omega
            have h2 : (3 * pIdx) % 3 = 0 := by omega
            simp only [σ, idE9, show ¬(κ + 3 * pIdx < κ) by omega,
              show κ + 3 * pIdx < κ + 3 * pLen by omega, ↓reduceIte, Nat.add_sub_cancel_left,
              h1, h2]
          have hσ_A : ∀ pIdx < pLen, σ (idA9 κ pIdx) = pre3 pIdx := by
            intro pIdx hpIdx
            have h1 : (3 * pIdx + 1) / 3 = pIdx := by omega
            have h2 : (3 * pIdx + 1) % 3 = 1 := by omega
            simp only [σ, idA9, show ¬(κ + 3 * pIdx + 1 < κ) by omega,
              show κ + 3 * pIdx + 1 < κ + 3 * pLen by omega, ↓reduceIte,
              show κ + 3 * pIdx + 1 - κ = 3 * pIdx + 1 by omega, h1, h2]
            simp
          have hσ_B : ∀ pIdx < pLen, σ (idB9 κ pIdx) = suf3 pIdx := by
            intro pIdx hpIdx
            have h1 : (3 * pIdx + 2) / 3 = pIdx := by omega
            have h2 : (3 * pIdx + 2) % 3 = 2 := by omega
            simp only [σ, idB9, show ¬(κ + 3 * pIdx + 2 < κ) by omega,
              show κ + 3 * pIdx + 2 < κ + 3 * pLen by omega, ↓reduceIte,
              show κ + 3 * pIdx + 2 - κ = 3 * pIdx + 2 by omega, h1, h2]
            simp
          have hσ_J1L : ∀ i < κ, σ (idJ1L9 κ pLen i) = pre1 i := by
            intro i hi
            simp only [σ, idJ1L9, show ¬(κ + 3 * pLen + 2 * i < κ) by omega,
              show ¬(κ + 3 * pLen + 2 * i < κ + 3 * pLen) by omega,
              show κ + 3 * pLen + 2 * i < 3 * κ + 3 * pLen by omega, ↓reduceIte,
              Nat.add_sub_cancel_left, show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega]
          have hσ_J1R : ∀ i < κ, σ (idJ1R9 κ pLen i) = suf1 i := by
            intro i hi
            simp only [σ, idJ1R9, show ¬(κ + 3 * pLen + 2 * i + 1 < κ) by omega,
              show ¬(κ + 3 * pLen + 2 * i + 1 < κ + 3 * pLen) by omega,
              show κ + 3 * pLen + 2 * i + 1 < 3 * κ + 3 * pLen by omega, ↓reduceIte,
              show κ + 3 * pLen + 2 * i + 1 - (κ + 3 * pLen) = 2 * i + 1 by omega,
              show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
            simp
          have hσ_J2L : ∀ pIdx < pLen, σ (idJ2L9 κ pLen pIdx) = pre2 pIdx := by
            intro pIdx _
            simp only [σ, idJ2L9, show ¬(3 * κ + 3 * pLen + 4 * pIdx < κ) by omega,
              show ¬(3 * κ + 3 * pLen + 4 * pIdx < κ + 3 * pLen) by omega,
              show ¬(3 * κ + 3 * pLen + 4 * pIdx < 3 * κ + 3 * pLen) by omega, ↓reduceIte,
              Nat.add_sub_cancel_left, show (4 * pIdx) % 4 = 0 by omega,
              show (4 * pIdx) / 4 = pIdx by omega]
          have hσ_J2R : ∀ pIdx < pLen, σ (idJ2R9 κ pLen pIdx) = suf2 pIdx := by
            intro pIdx _
            simp only [σ, idJ2R9, show ¬(3 * κ + 3 * pLen + 4 * pIdx + 1 < κ) by omega,
              show ¬(3 * κ + 3 * pLen + 4 * pIdx + 1 < κ + 3 * pLen) by omega,
              show ¬(3 * κ + 3 * pLen + 4 * pIdx + 1 < 3 * κ + 3 * pLen) by omega, ↓reduceIte,
              show 3 * κ + 3 * pLen + 4 * pIdx + 1 - (3 * κ + 3 * pLen) = 4 * pIdx + 1 by omega,
              show (4 * pIdx + 1) % 4 = 1 by omega, show (4 * pIdx + 1) / 4 = pIdx by omega]
            simp
          have hσ_J4R : ∀ pIdx < pLen,
              σ (idJ4R9 κ pLen pIdx) = [u (ps.getD pIdx (0, 0)).2] ++ suf3 pIdx := by
            intro pIdx _
            simp only [σ, idJ4R9, show ¬(3 * κ + 3 * pLen + 4 * pIdx + 2 < κ) by omega,
              show ¬(3 * κ + 3 * pLen + 4 * pIdx + 2 < κ + 3 * pLen) by omega,
              show ¬(3 * κ + 3 * pLen + 4 * pIdx + 2 < 3 * κ + 3 * pLen) by omega, ↓reduceIte,
              show 3 * κ + 3 * pLen + 4 * pIdx + 2 - (3 * κ + 3 * pLen) = 4 * pIdx + 2 by omega,
              show (4 * pIdx + 2) % 4 = 2 by omega, show (4 * pIdx + 2) / 4 = pIdx by omega]
            simp
          have hσ_J5L : ∀ pIdx < pLen,
              σ (idJ5L9 κ pLen pIdx) = pre3 pIdx ++ [u (ps.getD pIdx (0, 0)).1] := by
            intro pIdx _
            simp only [σ, idJ5L9, show ¬(3 * κ + 3 * pLen + 4 * pIdx + 3 < κ) by omega,
              show ¬(3 * κ + 3 * pLen + 4 * pIdx + 3 < κ + 3 * pLen) by omega,
              show ¬(3 * κ + 3 * pLen + 4 * pIdx + 3 < 3 * κ + 3 * pLen) by omega, ↓reduceIte,
              show 3 * κ + 3 * pLen + 4 * pIdx + 3 - (3 * κ + 3 * pLen) = 4 * pIdx + 3 by omega,
              show (4 * pIdx + 3) % 4 = 3 by omega, show (4 * pIdx + 3) / 4 = pIdx by omega]
            simp
          refine ⟨?_, σ, ?_, ?_⟩
          · intro eq heq
            simp only [eqs1, eqs2, List.mem_append, List.mem_map, List.mem_range,
              List.mem_flatMap] at heq
            rcases heq with ⟨i, _, rfl⟩ | ⟨⟨p, pIdx⟩, _, hm⟩
            · exact ⟨by simp [mkT1], by simp⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl <;> exact ⟨by simp [t2, t3, mkTEdge], by simp⟩
          · intro b hb
            obtain ⟨eq, heq, hbm⟩ := StringEquationsSystem.mem_blockVars_iff.1 hb
            simp only [eqs1, eqs2, List.mem_append, List.mem_map, List.mem_range,
              List.mem_flatMap] at heq
            rcases heq with ⟨i, hi, rfl⟩ | ⟨⟨p, pIdx⟩, hmem, hm⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
              rcases hbm with h | h | h
              · rw [h, hσ_J1L i hi]; exact hpre1_ne i hi
              · rw [h, hσ_X i hi]; simp
              · rw [h, hσ_J1R i hi]; exact hsuf1_ne i hi
            · have hpIdx : pIdx < pLen := by
                obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
                simp only [List.length_zipIdx] at hk
                simp only [List.getElem_zipIdx, Nat.zero_add] at hget
                rw [← (Prod.mk.inj hget).2]; exact hk
              obtain ⟨hp1, hp2, _⟩ := mem_orderedPairs_iff.1 (mem_of_mem_zipIdx hmem)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl <;>
                (simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm;
                 rcases hbm with rfl | rfl | rfl)
              · rw [hσ_J2L pIdx hpIdx]; exact hpre2_ne pIdx hpIdx
              · rw [hσ_E pIdx hpIdx]; simp
              · rw [hσ_J2R pIdx hpIdx]; exact hsuf2_ne pIdx hpIdx
              · rw [hσ_A pIdx hpIdx]; exact hpre3_ne pIdx hpIdx
              · rw [hσ_E pIdx hpIdx]; simp
              · rw [hσ_B pIdx hpIdx]; exact hsuf3_ne pIdx hpIdx
              · rw [hσ_A pIdx hpIdx]; exact hpre3_ne pIdx hpIdx
              · rw [hσ_X p.1 hp1]; simp
              · rw [hσ_J4R pIdx hpIdx]; simp
              · rw [hσ_J5L pIdx hpIdx]; simp
              · rw [hσ_X p.2 hp2]; simp
              · rw [hσ_B pIdx hpIdx]; exact hsuf3_ne pIdx hpIdx
          · intro eq heq
            simp only [eqs1, eqs2, List.mem_append, List.mem_map, List.mem_range,
              List.mem_flatMap] at heq
            rcases heq with ⟨i, hi, rfl⟩ | ⟨⟨p, pIdx⟩, hmem, hm⟩
            · simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil, List.append_nil,
                hσ_J1L i hi, hσ_X i hi, hσ_J1R i hi, hT1_eq i hi, List.append_assoc]
            · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
              simp only [List.length_zipIdx] at hk
              simp only [List.getElem_zipIdx, Nat.zero_add] at hget
              have hpIdx_eq : k = pIdx := (Prod.mk.inj hget).2
              subst hpIdx_eq
              have hp_eq : ps.getD k (0, 0) = p := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, (Prod.mk.inj hget).1]
              obtain ⟨hp1, hp2, _⟩ := mem_orderedPairs_iff.1 (mem_of_mem_zipIdx hmem)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl
              · simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil, List.append_nil,
                  hσ_J2L k hk, hσ_E k hk, hσ_J2R k hk, t2, hT2_eq k hk, List.append_assoc]
              · simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil, List.append_nil,
                  hσ_A k hk, hσ_E k hk, hσ_B k hk, t3, hT3_eq k hk, List.append_assoc]
              · simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil, List.append_nil,
                  hσ_A k hk, hσ_X p.1 hp1, hσ_J4R k hk, hp_eq, t3, hT3_eq k hk, List.append_assoc]
                rfl
              · simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil, List.append_nil,
                  hσ_J5L k hk, hσ_X p.2 hp2, hσ_B k hk, hp_eq, t3, hT3_eq k hk, List.append_assoc]
                rfl
        · -- Backward direction `(⇐)`
          rintro ⟨_, σ, hne, hsat⟩
          have hes_lt : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he ↦
            ⟨(mem_directedAdjIndices_iff.1 he).1, (mem_directedAdjIndices_iff.1 he).2.1⟩
          have hmem_T1 : ∀ i < κ,
              ⟨mkT1 sx (colorPartIndices x.graph (x.parts.getD i [])),
                [idJ1L9 κ pLen i, idX9 i, idJ1R9 κ pLen i]⟩ ∈ eqs1 ++ eqs2 := fun i hi ↦
            List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
          have hpair_eqs : ∀ i j, i < j → j < κ → ∃ pIdx < pLen,
              ⟨t2, [idJ2L9 κ pLen pIdx, idE9 κ pIdx, idJ2R9 κ pLen pIdx]⟩ ∈ eqs1 ++ eqs2 ∧
              ⟨t3, [idA9 κ pIdx, idE9 κ pIdx, idB9 κ pIdx]⟩ ∈ eqs1 ++ eqs2 ∧
              ⟨t3, [idA9 κ pIdx, idX9 i, idJ4R9 κ pLen pIdx]⟩ ∈ eqs1 ++ eqs2 ∧
              ⟨t3, [idJ5L9 κ pLen pIdx, idX9 j, idB9 κ pIdx]⟩ ∈ eqs1 ++ eqs2 := by
            intro i j hij hj
            have hp : (i, j) ∈ ps := mem_orderedPairs_iff.2 ⟨hij.trans hj, hj, hij⟩
            obtain ⟨pIdx, hpIdx, hget⟩ := List.getElem_of_mem hp
            have hmem_z : ((i, j), pIdx) ∈ ps.zipIdx := by
              have h' : ps.zipIdx[pIdx]'(by simp [hpIdx]) ∈ ps.zipIdx := List.getElem_mem _
              simpa [hget] using h'
            refine ⟨pIdx, hpIdx, ?_, ?_, ?_, ?_⟩ <;>
              exact List.mem_append_right _ (List.mem_flatMap.2 ⟨((i, j), pIdx), hmem_z, by simp⟩)
          have hX_single : ∀ i < κ, ∃ u ∈ colorPartIndices x.graph (x.parts.getD i []),
              σ (idX9 i) = [u] := by
            intro i hi
            have h1 := hsat _ (hmem_T1 i hi)
            simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil,
              List.append_nil] at h1
            have hinf1 : σ (idX9 i) <:+: mkT1 sx (colorPartIndices x.graph (x.parts.getD i [])) :=
              ⟨σ (idJ1L9 κ pLen i), σ (idJ1R9 κ pLen i), by simpa [List.append_assoc] using h1⟩
            have hinf3 : σ (idX9 i) <:+: t3 := by
              by_cases hi0 : i = 0
              · subst hi0
                obtain ⟨pIdx, _, _, _, heq4, _⟩ := hpair_eqs 0 1 (by omega) (by omega)
                have h4 := hsat _ heq4
                simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil,
                  List.append_nil] at h4
                exact ⟨σ (idA9 κ pIdx), σ (idJ4R9 κ pLen pIdx),
                  by simpa [List.append_assoc] using h4⟩
              · obtain ⟨pIdx, _, _, _, _, heq5⟩ := hpair_eqs 0 i (by omega) hi
                have h5 := hsat _ heq5
                simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil,
                  List.append_nil] at h5
                exact ⟨σ (idJ5L9 κ pLen pIdx), σ (idB9 κ pIdx),
                  by simpa [List.append_assoc] using h5⟩
            have hX_lt : ∀ a ∈ σ (idX9 i), a < sx := by
              intro a ha
              have ha1 := hinf1.subset ha
              have ha3 := hinf3.subset ha
              have hle1 : a < n ∨ a = sx := by
                simp only [mkT1, List.mem_append, List.mem_flatMap,
                  List.mem_cons, List.not_mem_nil, or_false] at ha1
                rcases ha1 with rfl | ⟨u, hu, rfl | rfl⟩
                · exact Or.inr rfl
                · exact Or.inl (mem_colorPartIndices_iff.1 hu).1
                · exact Or.inr rfl
              have hle3 : a < n ∨ a = sz := by
                simp only [t3, mkTEdge, List.mem_append, List.mem_flatMap,
                  List.mem_cons, List.not_mem_nil, or_false] at ha3
                rcases ha3 with rfl | ⟨e, he, rfl | rfl | rfl⟩
                · exact Or.inr rfl
                · exact Or.inl (hes_lt e he).1
                · exact Or.inl (hes_lt e he).2
                · exact Or.inr rfl
              omega
            have hlen1 := mkT1_infix_len_le_one
              (fun u hu ↦ (mem_colorPartIndices_iff.1 hu).1) hinf1 hX_lt
            have hneX : σ (idX9 i) ≠ [] := hne (idX9 i)
              (StringEquationsSystem.mem_blockVars_iff.2 ⟨_, hmem_T1 i hi, by simp⟩)
            rcases h : σ (idX9 i) with _ | ⟨u, rest⟩
            · exact absurd h hneX
            · cases rest with
              | cons _ _ => simp [h] at hlen1
              | nil =>
                have hu_mem : u ∈ mkT1 sx (colorPartIndices x.graph (x.parts.getD i [])) :=
                  hinf1.subset (by simp [h])
                have hu_lt : u < sx := hX_lt u (by simp [h])
                simp only [mkT1, List.mem_append, List.mem_flatMap,
                  List.mem_cons, List.not_mem_nil, or_false] at hu_mem
                rcases hu_mem with h' | ⟨w, hw, rfl | h'⟩
                · omega
                · exact ⟨u, hw, rfl⟩
                · omega
          classical
          choose! u hu_part hu_eq using hX_single
          refine ⟨hkp, (List.range κ).map fun i ↦ vs.getD (u i) 0, by simp [κ], ?_, ?_⟩
          · intro i hi
            simp only [List.getElem_map, List.getElem_range]
            have hmem := (mem_colorPartIndices_iff.1 (hu_part i hi)).2
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hmem
          · intro i j hi hj hij
            simp only [List.length_map, List.length_range] at hi hj
            simp only [List.getElem_map, List.getElem_range]
            obtain ⟨pIdx, _, heq2, heq3, heq4, heq5⟩ := hpair_eqs i j hij hj
            have h2 := hsat _ heq2
            have h3 := hsat _ heq3
            have h4 := hsat _ heq4
            have h5 := hsat _ heq5
            simp only [satisfiesEquation_iff, evalBlocks_cons, evalBlocks_nil,
              List.append_nil] at h2 h3 h4 h5
            have hinf2 : σ (idE9 κ pIdx) <:+: t2 :=
              ⟨σ (idJ2L9 κ pLen pIdx), σ (idJ2R9 κ pLen pIdx),
                by simpa [List.append_assoc] using h2⟩
            have hinf3 : σ (idE9 κ pIdx) <:+: t3 :=
              ⟨σ (idA9 κ pIdx), σ (idB9 κ pIdx), by simpa [List.append_assoc] using h3⟩
            have hE_lt : ∀ a ∈ σ (idE9 κ pIdx), a < sz := by
              intro a ha
              have ha2 := hinf2.subset ha
              have ha3 := hinf3.subset ha
              have hle2 : a < n ∨ a = sy := by
                simp only [t2, mkTEdge, List.mem_append, List.mem_flatMap,
                  List.mem_cons, List.not_mem_nil, or_false] at ha2
                rcases ha2 with rfl | ⟨e, he, rfl | rfl | rfl⟩
                · exact Or.inr rfl
                · exact Or.inl (hes_lt e he).1
                · exact Or.inl (hes_lt e he).2
                · exact Or.inr rfl
              have hle3 : a < n ∨ a = sz := by
                simp only [t3, mkTEdge, List.mem_append, List.mem_flatMap,
                  List.mem_cons, List.not_mem_nil, or_false] at ha3
                rcases ha3 with rfl | ⟨e, he, rfl | rfl | rfl⟩
                · exact Or.inr rfl
                · exact Or.inl (hes_lt e he).1
                · exact Or.inl (hes_lt e he).2
                · exact Or.inr rfl
              omega
            obtain ⟨hE_len, hE_edge⟩ := mkTEdge_infix_lt_sep
              (fun e he ↦ ⟨(hes_lt e he).1.trans (by omega), (hes_lt e he).2.trans (by omega)⟩)
              hinf3 hE_lt
            have hE_ne : σ (idE9 κ pIdx) ≠ [] := hne (idE9 κ pIdx)
              (StringEquationsSystem.mem_blockVars_iff.2 ⟨_, heq3, by simp⟩)
            -- `σ (idE9 κ pIdx)` starts with `u i` (from `h3` & `h4`) and ends with `u j` (`h3` &
            -- `h5`)
            have hhead : (σ (idE9 κ pIdx)).head? = some (u i) := by
              have heq_r : σ (idE9 κ pIdx) ++ σ (idB9 κ pIdx) =
                  [u i] ++ σ (idJ4R9 κ pLen pIdx) := by
                have := h3.trans h4.symm
                rw [hu_eq i hi] at this
                exact List.append_cancel_left this
              rcases hE : σ (idE9 κ pIdx) with _ | ⟨a, as⟩
              · exact absurd hE hE_ne
              · rw [hE] at heq_r; simp at heq_r; simp [heq_r.1]
            have hlast : (σ (idE9 κ pIdx)).getLast? = some (u j) := by
              have heq_l : σ (idA9 κ pIdx) ++ σ (idE9 κ pIdx) =
                  σ (idJ5L9 κ pLen pIdx) ++ [u j] := by
                have := h3.trans h5.symm
                rw [hu_eq j hj, ← List.append_assoc, ← List.append_assoc] at this
                exact List.append_cancel_right this
              have := congrArg List.getLast? heq_l
              rw [List.getLast?_append_of_ne_nil _ hE_ne,
                List.getLast?_append_of_ne_nil _ (by simp)] at this
              simpa using this
            have hui_ne_uj : u i ≠ u j := by
              intro hEq
              have hi_mem : vs.getD (u i) 0 ∈ x.parts[i]'hi := by
                have hm := (mem_colorPartIndices_iff.1 (hu_part i hi)).2
                simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hm
              have hj_mem : vs.getD (u j) 0 ∈ x.parts[j]'hj := by
                have hm := (mem_colorPartIndices_iff.1 (hu_part j hj)).2
                simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hm
              rw [hEq] at hi_mem
              exact hkp.ne_of_mem_parts hi hj (Nat.ne_of_lt hij) hi_mem hj_mem rfl
            have hE_eq : σ (idE9 κ pIdx) = [u i, u j] := by
              rcases hE : σ (idE9 κ pIdx) with _ | ⟨a, rest⟩
              · exact absurd hE hE_ne
              · cases rest with
                | nil =>
                  rw [hE] at hhead hlast
                  simp only [List.head?_cons, List.getLast?_singleton,
                    Option.some.injEq] at hhead hlast
                  exact absurd (hhead.symm.trans hlast) hui_ne_uj
                | cons b rest' =>
                  cases rest' with
                  | cons _ _ => rw [hE] at hE_len; simp at hE_len
                  | nil =>
                    rw [hE] at hhead hlast
                    simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
                      Option.some.injEq] at hhead hlast
                    rw [hhead, hlast]
            exact (mem_directedAdjIndices_iff.1 (hE_edge (u i) (u j) hE_eq)).2.2

/-- `mcToSize3` is computable in polynomial time. -/
theorem computableInPolyTime_mcToSize3 :
    ComputableInPolyTime mcToSize3 encMulticoloredCliqueInstance encStringEquations := by
  unfold mcToSize3
  have hG : ComputableInPolyTime (fun x : MulticoloredCliqueInstance ↦ x.graph)
      encMulticoloredCliqueInstance encGraph := by fun_prop
  have hparts : ComputableInPolyTime (fun x : MulticoloredCliqueInstance ↦ x.parts)
      encMulticoloredCliqueInstance encColorParts := by fun_prop
  have hκ : ComputableInPolyTime (fun x : MulticoloredCliqueInstance ↦ x.parts.length)
      encMulticoloredCliqueInstance encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hparts
  have hvs : ComputableInPolyTime (fun x : MulticoloredCliqueInstance ↦ x.graph.distinctVertices)
      encMulticoloredCliqueInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦ x.graph.distinctVertices.length)
      encMulticoloredCliqueInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvs
  have hes : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦ directedAdjIndices x.graph)
      encMulticoloredCliqueInstance (encList (encPair encUnary encUnary)) := by
    unfold directedAdjIndices
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
    let encMU := encPair encMulticoloredCliqueInstance encUnary
    have hGMU := hG.comp (.fst encMulticoloredCliqueInstance encUnary)
    have hvsMU := hvs.comp (.fst encMulticoloredCliqueInstance encUnary)
    have hnMU := hn.comp (.fst encMulticoloredCliqueInstance encUnary)
    have huMU : ComputableInPolyTime (fun z : MulticoloredCliqueInstance × ℕ ↦ z.2)
        encMU encUnary := .snd encMulticoloredCliqueInstance encUnary
    have hfilt : ComputableInPolyTime
        (fun z : MulticoloredCliqueInstance × ℕ ↦
          (List.range z.1.graph.distinctVertices.length).filter fun v ↦
            z.1.graph.adjBool (z.1.graph.distinctVertices.getD z.2 0)
              (z.1.graph.distinctVertices.getD v 0))
        encMU (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hnMU) ?_
      let encMUV := encPair encMU encUnary
      have hGMUV := hGMU.comp (.fst encMU encUnary)
      have hvsMUV := hvsMU.comp (.fst encMU encUnary)
      have hvu := ComputableInPolyTime.listGetDWithInput (encA := encNat) hvsMUV
        (huMU.comp (.fst encMU encUnary)) 0
      have hvv := ComputableInPolyTime.listGetDWithInput (encA := encNat) hvsMUV
        (.snd encMU encUnary) 0
      exact Graph.computableInPolyTime_adjBool_comp hGMUV hvu hvv
    exact ComputableInPolyTime.mapWithInput hfilt
      ((huMU.comp (.fst encMU encUnary)).prod (.snd encMU encUnary))
  have hbad1 : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦
        !x.isKPartiteBool || x.parts.any fun p ↦ decide (p.length = 0))
      encMulticoloredCliqueInstance encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp computableInPolyTime_isKPartiteBool)
      (ComputableInPolyTime.anyWithInput hparts
        (ComputableInPolyTime.decide_eq'
          ((ComputableInPolyTime.length_list encNat).comp (.snd _ _))
          (ComputableInPolyTime.const 0)))
  have hκ1 : ComputableInPolyTime (fun x : MulticoloredCliqueInstance ↦ decide (x.parts.length ≤ 1))
      encMulticoloredCliqueInstance encBool :=
    ComputableInPolyTime.unary_le' hκ (ComputableInPolyTime.const 1)
  have hes0 : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦ decide ((directedAdjIndices x.graph).length = 0))
      encMulticoloredCliqueInstance encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list _).comp hes) (ComputableInPolyTime.const 0)
  have hmain : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦
        let κ := x.parts.length
        let n := x.graph.distinctVertices.length
        let es := directedAdjIndices x.graph
        let ps := orderedPairs κ
        let pLen := ps.length
        let sx := n
        let sy := n + 1
        let sz := n + 2
        let t2 := mkTEdge sy es
        let t3 := mkTEdge sz es
        let eqs1 : List StringEquation := (List.range κ).map fun i ↦
          ⟨mkT1 sx (colorPartIndices x.graph (x.parts.getD i [])),
            [idJ1L9 κ pLen i, idX9 i, idJ1R9 κ pLen i]⟩
        let eqs2 : List StringEquation := ps.zipIdx.flatMap fun (p, pIdx) ↦
          [⟨t2, [idJ2L9 κ pLen pIdx, idE9 κ pIdx, idJ2R9 κ pLen pIdx]⟩,
           ⟨t3, [idA9 κ pIdx, idE9 κ pIdx, idB9 κ pIdx]⟩,
           ⟨t3, [idA9 κ pIdx, idX9 p.1, idJ4R9 κ pLen pIdx]⟩,
           ⟨t3, [idJ5L9 κ pLen pIdx, idX9 p.2, idB9 κ pIdx]⟩]
        (⟨eqs1 ++ eqs2⟩ : StringEquationsSystem))
      encMulticoloredCliqueInstance encStringEquations := by
    have hps := computableInPolyTime_orderedPairs.comp hκ
    have hpLen := (ComputableInPolyTime.length_list _).comp hps
    have hmkTEdge : ∀ (off : ℕ),
        ComputableInPolyTime
          (fun x : MulticoloredCliqueInstance ↦
            mkTEdge (x.graph.distinctVertices.length + off) (directedAdjIndices x.graph))
          encMulticoloredCliqueInstance (encList encNat) := by
      intro off
      unfold mkTEdge
      have hsep := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const off)
      have h0 := ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hsep)
        (ComputableInPolyTime.const [])
      have hflat : ComputableInPolyTime
          (fun x : MulticoloredCliqueInstance ↦
            (directedAdjIndices x.graph).flatMap fun e ↦
              [e.1, e.2, x.graph.distinctVertices.length + off])
          encMulticoloredCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput hes ?_
        let encP := encPair encUnary encUnary
        have he1 := ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.fst encUnary encUnary).comp
            (.snd encMulticoloredCliqueInstance encP))
        have he2 := ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd encUnary encUnary).comp
            (.snd encMulticoloredCliqueInstance encP))
        have hs := ComputableInPolyTime.unary_to_binary.comp
          (hsep.comp (.fst encMulticoloredCliqueInstance encP))
        exact ComputableInPolyTime.cons' he1
          (ComputableInPolyTime.cons' he2
            (ComputableInPolyTime.cons' hs (ComputableInPolyTime.const [])))
      exact ComputableInPolyTime.listAppend' h0 hflat
    have ht2 := hmkTEdge 1
    have ht3 := hmkTEdge 2
    have heqs1 : ComputableInPolyTime
        (fun x : MulticoloredCliqueInstance ↦
          (List.range x.parts.length).map fun i ↦
            StringEquation.mk
              (mkT1 x.graph.distinctVertices.length (colorPartIndices x.graph (x.parts.getD i [])))
              [idJ1L9 x.parts.length (orderedPairs x.parts.length).length i,
                idX9 i,
                idJ1R9 x.parts.length (orderedPairs x.parts.length).length i])
        encMulticoloredCliqueInstance (encList encStringEquation) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hκ) ?_
      let encMI := encPair encMulticoloredCliqueInstance encUnary
      have hκI := hκ.comp (.fst encMulticoloredCliqueInstance encUnary)
      have hpLenI := hpLen.comp (.fst encMulticoloredCliqueInstance encUnary)
      have hnI := hn.comp (.fst encMulticoloredCliqueInstance encUnary)
      have hvsI := hvs.comp (.fst encMulticoloredCliqueInstance encUnary)
      have hiI : ComputableInPolyTime (fun z : MulticoloredCliqueInstance × ℕ ↦ z.2)
          encMI encUnary := .snd encMulticoloredCliqueInstance encUnary
      have hpartI := ComputableInPolyTime.listGetDWithInput (encA := encList encNat)
        (hparts.comp (.fst encMulticoloredCliqueInstance encUnary)) hiI []
      have hpartIdx : ComputableInPolyTime
          (fun z : MulticoloredCliqueInstance × ℕ ↦
            colorPartIndices z.1.graph (z.1.parts.getD z.2 []))
          encMI (encList encUnary) := by
        unfold colorPartIndices
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hnI) ?_
        have hvU := ComputableInPolyTime.listGetDWithInput (encA := encNat)
          (hvsI.comp (.fst encMI encUnary)) (.snd encMI encUnary) 0
        exact ComputableInPolyTime.decide_mem (hpartI.comp (.fst encMI encUnary)) hvU
      have htgt1 : ComputableInPolyTime
          (fun z : MulticoloredCliqueInstance × ℕ ↦
            mkT1 z.1.graph.distinctVertices.length
              (colorPartIndices z.1.graph (z.1.parts.getD z.2 [])))
          encMI (encList encNat) := by
        unfold mkT1
        have h0 := ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hnI)
          (ComputableInPolyTime.const [])
        have hflat := ComputableInPolyTime.flatMapWithInput
          (f := fun z u ↦ [u, z.1.graph.distinctVertices.length]) hpartIdx
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.unary_to_binary.comp (.snd encMI encUnary))
            (ComputableInPolyTime.cons'
              (ComputableInPolyTime.unary_to_binary.comp (hnI.comp (.fst encMI encUnary)))
              (ComputableInPolyTime.const [])))
        exact ComputableInPolyTime.listAppend' h0 hflat
      have hbase := ComputableInPolyTime.unary_add' hκI
        (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hpLenI))
      have h2i := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hiI)
      have hj1l := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hbase h2i)
      have hx := ComputableInPolyTime.unary_to_binary.comp hiI
      have hj1r := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hbase h2i)
          (ComputableInPolyTime.const 1))
      exact computableInPolyTime_eq_mk htgt1
        (ComputableInPolyTime.cons' hj1l
          (ComputableInPolyTime.cons' hx
            (ComputableInPolyTime.cons' hj1r (ComputableInPolyTime.const []))))
    have heqs2 : ComputableInPolyTime
        (fun x : MulticoloredCliqueInstance ↦
          (orderedPairs x.parts.length).zipIdx.flatMap fun (p, pIdx) ↦
            [StringEquation.mk
              (mkTEdge (x.graph.distinctVertices.length + 1) (directedAdjIndices x.graph))
              [idJ2L9 x.parts.length (orderedPairs x.parts.length).length pIdx,
                idE9 x.parts.length pIdx,
                idJ2R9 x.parts.length (orderedPairs x.parts.length).length pIdx],
             ⟨mkTEdge (x.graph.distinctVertices.length + 2) (directedAdjIndices x.graph),
              [idA9 x.parts.length pIdx, idE9 x.parts.length pIdx, idB9 x.parts.length pIdx]⟩,
             ⟨mkTEdge (x.graph.distinctVertices.length + 2) (directedAdjIndices x.graph),
              [idA9 x.parts.length pIdx, idX9 p.1,
                idJ4R9 x.parts.length (orderedPairs x.parts.length).length pIdx]⟩,
             ⟨mkTEdge (x.graph.distinctVertices.length + 2) (directedAdjIndices x.graph),
              [idJ5L9 x.parts.length (orderedPairs x.parts.length).length pIdx, idX9 p.2,
                idB9 x.parts.length pIdx]⟩])
        encMulticoloredCliqueInstance (encList encStringEquation) := by
      refine ComputableInPolyTime.flatMapWithInput
        ((ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hps) ?_
      let encZ := encPair (encPair encUnary encUnary) encUnary
      have hκZ := hκ.comp (.fst encMulticoloredCliqueInstance encZ)
      have hpLenZ := hpLen.comp (.fst encMulticoloredCliqueInstance encZ)
      have ht2Z := ht2.comp (.fst encMulticoloredCliqueInstance encZ)
      have ht3Z := ht3.comp (.fst encMulticoloredCliqueInstance encZ)
      have hp1 := (ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
          (.snd encMulticoloredCliqueInstance encZ))
      have hp2 := (ComputableInPolyTime.snd encUnary encUnary).comp
        ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
          (.snd encMulticoloredCliqueInstance encZ))
      have hpIdx := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp
        (.snd encMulticoloredCliqueInstance encZ)
      have h3p := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hpIdx)
      have hE := ComputableInPolyTime.unary_add' hκZ h3p
      have hA := ComputableInPolyTime.unary_add' hE (ComputableInPolyTime.const 1)
      have hB := ComputableInPolyTime.unary_add' hE (ComputableInPolyTime.const 2)
      have hbaseJ := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hκZ))
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hpLenZ)))
        (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 4).prod hpIdx))
      have hJ2L := ComputableInPolyTime.unary_to_binary.comp hbaseJ
      have hJ2R := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hbaseJ (ComputableInPolyTime.const 1))
      have hJ4R := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hbaseJ (ComputableInPolyTime.const 2))
      have hJ5L := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hbaseJ (ComputableInPolyTime.const 3))
      have hEb := ComputableInPolyTime.unary_to_binary.comp hE
      have hAb := ComputableInPolyTime.unary_to_binary.comp hA
      have hBb := ComputableInPolyTime.unary_to_binary.comp hB
      have hX1 := ComputableInPolyTime.unary_to_binary.comp hp1
      have hX2 := ComputableInPolyTime.unary_to_binary.comp hp2
      have heq2_1 := computableInPolyTime_eq_mk ht2Z
        (ComputableInPolyTime.cons' hJ2L (ComputableInPolyTime.cons' hEb
          (ComputableInPolyTime.cons' hJ2R (ComputableInPolyTime.const []))))
      have heq2_2 := computableInPolyTime_eq_mk ht3Z
        (ComputableInPolyTime.cons' hAb (ComputableInPolyTime.cons' hEb
          (ComputableInPolyTime.cons' hBb (ComputableInPolyTime.const []))))
      have heq2_3 := computableInPolyTime_eq_mk ht3Z
        (ComputableInPolyTime.cons' hAb (ComputableInPolyTime.cons' hX1
          (ComputableInPolyTime.cons' hJ4R (ComputableInPolyTime.const []))))
      have heq2_4 := computableInPolyTime_eq_mk ht3Z
        (ComputableInPolyTime.cons' hJ5L (ComputableInPolyTime.cons' hX2
          (ComputableInPolyTime.cons' hBb (ComputableInPolyTime.const []))))
      exact ComputableInPolyTime.cons' heq2_1
        (ComputableInPolyTime.cons' heq2_2
          (ComputableInPolyTime.cons' heq2_3
            (ComputableInPolyTime.cons' heq2_4 (ComputableInPolyTime.const []))))
    exact computableInPolyTime_sys_mk (ComputableInPolyTime.listAppend' heqs1 heqs2)
  exact ComputableInPolyTime.ite' hbad1 (ComputableInPolyTime.const noSize3)
    (ComputableInPolyTime.ite' hκ1 (ComputableInPolyTime.const yesSize3)
      (ComputableInPolyTime.ite' hes0 (ComputableInPolyTime.const noSize3) hmain))

/-- **Theorem 9 (`prop:W-hard-size3`, `arXiv:2104.14171`, §5)**:
`StringEquations` with duplicate-free equations of size `c = 3` (`maxEqSize = 3`, every equation
of length `3`) is `W[1]`-hard for parameter `r` (`numEquations`), and hence also for parameter `k`
(`numBlocks`, since `k ≤ 3r`). -/
theorem thm_9_StringEquations_dupFree_size3_wOneHard :
    WHard 1 (encRestricted encStringEquations fun sys ↦
        sys.IsDuplicateFree ∧ sys.maxEqSize = 3 ∧ ∀ eq ∈ sys.equations, eq.blocks.length = 3)
      (fun sys ↦ sys.1.numEquations) {sys | sys.1 ∈ StringEquations} ∧
    WHard 1 encStringEquations StringEquationsSystem.numEquations
      {sys | sys.IsDuplicateFree ∧ sys.maxEqSize = 3 ∧
        (∀ eq ∈ sys.equations, eq.blocks.length = 3) ∧ sys ∈ StringEquations} ∧
    WHard 1 encStringEquations StringEquationsSystem.numEquations StringEquations ∧
    WHard 1 (encRestricted encStringEquations fun sys ↦
        sys.IsDuplicateFree ∧ sys.maxEqSize = 3 ∧ ∀ eq ∈ sys.equations, eq.blocks.length = 3)
      (fun sys ↦ sys.1.numBlocks) {sys | sys.1 ∈ StringEquations} := by
  have hred : FPTReducible encMulticoloredCliqueInstance
      (encRestricted encStringEquations fun sys ↦
        sys.IsDuplicateFree ∧ sys.maxEqSize = 3 ∧ ∀ eq ∈ sys.equations, eq.blocks.length = 3)
      (fun x ↦ x.parts.length) (fun sys ↦ sys.1.numEquations)
      MulticoloredClique {sys | sys.1 ∈ StringEquations} :=
    FPTReducible.of_computableInPolyTime
      (computableInPolyTime_restricted_mk
        (fun x ↦ ⟨(mcToSize3_props x).1, (mcToSize3_props x).2.1, (mcToSize3_props x).2.2.1⟩)
        computableInPolyTime_mcToSize3)
      (h := fun κ ↦ 4 * κ * κ + κ + 2)
      (fun x ↦ (mcToSize3_props x).2.2.2)
      mcToSize3_mem_iff
  have hres : WHard 1 (encRestricted encStringEquations fun sys ↦
        sys.IsDuplicateFree ∧ sys.maxEqSize = 3 ∧ ∀ eq ∈ sys.equations, eq.blocks.length = 3)
      (fun sys ↦ sys.1.numEquations) {sys | sys.1 ∈ StringEquations} :=
    MulticoloredClique_wHard.trans hred
  obtain ⟨hsub, hamb⟩ := wHard_ambient_of_restricted
    (κB := StringEquationsSystem.numEquations) hres
  have hk : WHard 1 (encRestricted encStringEquations fun sys ↦
        sys.IsDuplicateFree ∧ sys.maxEqSize = 3 ∧ ∀ eq ∈ sys.equations, eq.blocks.length = 3)
      (fun sys ↦ sys.1.numBlocks) {sys | sys.1 ∈ StringEquations} :=
    hres.trans (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id'
      (h := fun r ↦ r * 3) (fun sys ↦ by
        have hle := sys.1.numBlocks_le_mul
        rw [sys.2.2.1] at hle
        exact hle) fun _ ↦ Iff.rfl)
  refine ⟨hres, ?_, hamb, hk⟩
  simpa only [and_assoc] using hsub

/-- Non-vacuity witness for Theorem 9: the 3-colored triangle produces a non-degenerate
satisfiable duplicate-free size-3 instance. -/
theorem thm_9_nonvacuous :
    ∃ sys : StringEquationsSystem,
      sys.IsDuplicateFree ∧ sys.maxEqSize = 3 ∧
        (∀ eq ∈ sys.equations, eq.blocks.length = 3) ∧
        3 ≤ sys.numEquations ∧ 3 ≤ sys.numBlocks ∧ sys ∈ StringEquations := by
  let sys : StringEquationsSystem :=
    ⟨[⟨[0, 1, 2], [0, 1, 2]⟩, ⟨[1, 2, 0], [1, 2, 0]⟩, ⟨[2, 0, 1], [2, 0, 1]⟩]⟩
  refine ⟨sys, ?_, by decide, ?_, by decide, by decide, ?_⟩
  · intro eq heq
    simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl | rfl <;>
      · simp only [StringEquation.isDuplicateFree_iff]; decide
  · intro eq heq
    simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl | rfl <;> rfl
  · refine ⟨?_, fun b ↦ [b], fun _ _ ↦ by simp, ?_⟩
    · intro eq heq
      simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · intro eq heq
      simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with rfl | rfl | rfl <;> rfl

end Papers.arxiv_2104_14171
