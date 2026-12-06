module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devin C. Jean, Suk J. Seo, "Fault-tolerant
   Identifying Codes in Special Classes of Graphs", arXiv:2112.01685,
   https://arxiv.org/abs/2112.01685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01685.CubicGraphs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Infinite Cubic Tree $T_3$: Structure and Bellman Lower Bound ($4/7$)

Constructs the infinite $3$-regular tree $T_3$ (`infCubicTree`) on reduced words over `Fin 3`,
proves its vertex-transitivity, tree structure, exact ball sizes $|B_r| = 3 \cdot 2^r - 2$, and
the exact $12$-state rational Bellman potential lower bound $\mathrm{codeDensity}(T_3, S) \ge
4/7$ for Theorem 12 (`paper.md:259`) under standard Lean axioms.

## Main definitions

* `CubicTreeVertex`, `cubicRoot`, `infCubicTree`: the infinite cubic tree $T_3$.

## Main results

* `infCubicTree_isTree`, `infCubicTree_isCubic`, `infCubicTree_edist_root`: structural properties.
* `four_sevenths_le_vertexDensity_infCubicTree`, `four_sevenths_le_codeDensity_infCubicTree`:
  exact Bellman lower bound for Theorem 12.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2112_01685

open SimpleGraph Filter Topology

/-! ### 1. Graph Isomorphism Invariance of Metric-Ball Density and Tree RED:IC Criterion -/

/-- Graph isomorphisms preserve extended graph distance. -/
theorem iso_edist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.edist (e u) (e v) = G.edist u v := by
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    exact sInf_le ⟨p.map e.toHom, by simp⟩
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    let q : G.Walk u v := (p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
    exact sInf_le ⟨q, by simp [q]⟩

/-- Graph isomorphisms preserve closed metric balls. -/
private theorem iso_image_closedBallSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : V) (r : ℕ) :
    e '' closedBallSet G w r = closedBallSet H (e w) r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBallSet] at hx ⊢
    rw [iso_edist_eq]
    exact hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_closedBallSet] at hy ⊢
    rw [← iso_edist_eq e w (e.symm y), e.apply_symm_apply]
    exact hy

/-- Graph isomorphisms preserve `ballDensityRatio`. -/
private theorem iso_ballDensityRatio_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) (w : V) (r : ℕ) :
    ballDensityRatio H (e '' S) (e w) r = ballDensityRatio G S w r := by
  rw [ballDensityRatio_eq_div, ballDensityRatio_eq_div, ← iso_image_closedBallSet e w r,
    ← Set.image_inter e.injective, Set.ncard_image_of_injective _ e.injective,
    Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve `vertexDensity`. -/
private theorem iso_vertexDensity_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) (w : V) :
    vertexDensity H (e '' S) (e w) = vertexDensity G S w := by
  rw [vertexDensity_eq_limsup, vertexDensity_eq_limsup]
  congr 1
  ext r
  exact iso_ballDensityRatio_eq e S w r

/-! ### 2. The Infinite Cubic Tree $T_3$ (`infCubicTree`) and Theorem 12 -/

/-- Whether a word over `Fin 3` has no two consecutive identical letters. -/
@[expose]
def isReducedWord : List (Fin 3) → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a ≠ b) && isReducedWord (b :: l)

/-- Tail of a reduced word is reduced. -/
theorem isReducedWord_tail {a : Fin 3} {l : List (Fin 3)}
    (h : isReducedWord (a :: l) = true) : isReducedWord l = true := by
  cases l with
  | nil => rfl
  | cons b l' =>
    simp only [isReducedWord, Bool.and_eq_true] at h
    exact h.2

/-- Prepending a distinct letter to a reduced word yields a reduced word. -/
theorem isReducedWord_cons_of_ne {a b : Fin 3} {l : List (Fin 3)}
    (hab : a ≠ b) (h : isReducedWord (b :: l) = true) :
    isReducedWord (a :: b :: l) = true := by
  simp [isReducedWord, hab, h]

/-- A vertex of the infinite $3$-regular tree $T_3$, represented as a reduced word over `Fin 3`
(most recent step at the head). -/
@[ext]
structure CubicTreeVertex where
  /-- The reduced word from the root `[]` to this vertex. -/
  word : List (Fin 3)
  /-- Consecutive letters are distinct. -/
  reduced : isReducedWord word = true
  deriving DecidableEq

/-- The root vertex `[]` of $T_3$. -/
@[expose]
def cubicRoot : CubicTreeVertex := ⟨[], rfl⟩

/-- The word of `cubicRoot` is the empty list. -/
theorem cubicRoot_word : cubicRoot.word = [] := rfl

/-- The infinite $3$-regular (cubic) tree $T_3$ (`paper.md:259`). -/
@[expose]
def infCubicTree : SimpleGraph CubicTreeVertex where
  Adj u v := (∃ a : Fin 3, u.word = a :: v.word) ∨ (∃ a : Fin 3, v.word = a :: u.word)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨a, h⟩ | ⟨a, h⟩ <;>
    · have hl := congrArg List.length h
      simp at hl⟩

/-- Right-multiplication of a reduced word by a generator `c : Fin 3` in $\mathbb{Z}_2 *
\mathbb{Z}_2 * \mathbb{Z}_2$, realizing a vertex-transitive automorphism of $T_3$. -/
private def mulRightWord (c : Fin 3) : List (Fin 3) → List (Fin 3)
  | [] => [c]
  | [a] => if a = c then [] else [a, c]
  | a :: b :: l => a :: mulRightWord c (b :: l)

private theorem mulRightWord_reduced (c : Fin 3) :
    ∀ w : List (Fin 3), isReducedWord w = true → isReducedWord (mulRightWord c w) = true
  | [], _ => rfl
  | [a], _ => by
    unfold mulRightWord
    split_ifs with h
    · rfl
    · simp [isReducedWord, h]
  | a :: b :: l, h => by
    simp only [isReducedWord, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := mulRightWord_reduced c (b :: l) h.2
    cases l with
    | nil =>
      simp only [mulRightWord]
      split_ifs with hbc
      · rfl
      · exact isReducedWord_cons_of_ne h.1 (by simp [isReducedWord, hbc])
    | cons d l' =>
      simp only [mulRightWord] at ih ⊢
      exact isReducedWord_cons_of_ne h.1 ih

private theorem mulRightWord_involutive (c : Fin 3) :
    ∀ w : List (Fin 3), isReducedWord w = true → mulRightWord c (mulRightWord c w) = w
  | [], _ => by simp [mulRightWord]
  | [a], _ => by
    by_cases h : a = c
    · subst h; simp [mulRightWord]
    · simp [mulRightWord, h]
  | a :: b :: l, h => by
    simp only [isReducedWord, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := mulRightWord_involutive c (b :: l) h.2
    cases l with
    | nil =>
      simp only [mulRightWord]
      split_ifs with hbc
      · subst hbc
        simp [mulRightWord, h.1]
      · simp [mulRightWord]
    | cons d l' =>
      simp only [mulRightWord] at ih ⊢
      exact congrArg (a :: ·) ih

private theorem mulRightWord_append_singleton (c : Fin 3) :
    ∀ w : List (Fin 3), isReducedWord (w ++ [c]) = true → mulRightWord c (w ++ [c]) = w
  | [], _ => by simp [mulRightWord]
  | [a], h => by
    simp only [List.cons_append, List.nil_append, mulRightWord, ↓reduceIte]
  | a :: b :: l, h => by
    simp only [List.cons_append, mulRightWord]
    have htl : isReducedWord ((b :: l) ++ [c]) = true := by
      simpa using isReducedWord_tail h
    exact congrArg (a :: ·) (mulRightWord_append_singleton c (b :: l) htl)

private def stepAut (c : Fin 3) : infCubicTree ≃g infCubicTree where
  toFun u := ⟨mulRightWord c u.word, mulRightWord_reduced c u.word u.reduced⟩
  invFun u := ⟨mulRightWord c u.word, mulRightWord_reduced c u.word u.reduced⟩
  left_inv u := CubicTreeVertex.ext (mulRightWord_involutive c u.word u.reduced)
  right_inv u := CubicTreeVertex.ext (mulRightWord_involutive c u.word u.reduced)
  map_rel_iff' := by
    intro u v
    have hdir : ∀ x y : CubicTreeVertex, infCubicTree.Adj x y →
        infCubicTree.Adj ⟨mulRightWord c x.word, mulRightWord_reduced c x.word x.reduced⟩
          ⟨mulRightWord c y.word, mulRightWord_reduced c y.word y.reduced⟩ := by
      have hone : ∀ x y : CubicTreeVertex, (∃ a, x.word = a :: y.word) →
          infCubicTree.Adj ⟨mulRightWord c x.word, mulRightWord_reduced c x.word x.reduced⟩
            ⟨mulRightWord c y.word, mulRightWord_reduced c y.word y.reduced⟩ := by
        rintro ⟨xw, hxr⟩ ⟨yw, hyr⟩ ⟨a, hxy⟩
        dsimp only at hxy
        cases yw with
        | nil =>
          by_cases hac : a = c
          · right; refine ⟨c, ?_⟩; simp [hxy, mulRightWord, hac]
          · left; refine ⟨a, ?_⟩; simp [hxy, mulRightWord, hac]
        | cons b l =>
          left; refine ⟨a, ?_⟩; simp [hxy, mulRightWord]
      intro x y h
      rcases h with h | h
      · exact hone x y h
      · exact (hone y x h).symm
    refine ⟨fun h ↦ ?_, fun h ↦ hdir u v h⟩
    have h' := hdir _ _ h
    simpa [CubicTreeVertex.ext_iff, mulRightWord_involutive c u.word u.reduced,
      mulRightWord_involutive c v.word v.reduced] using h'

/-- Explicit graph automorphism of $T_3$ sending any vertex `u` to `cubicRoot`. -/
private theorem exists_aut_to_root (u : CubicTreeVertex) :
    ∃ e : infCubicTree ≃g infCubicTree, e u = cubicRoot := by
  suffices ∀ n : ℕ, ∀ v : CubicTreeVertex, v.word.length = n →
      ∃ e : infCubicTree ≃g infCubicTree, e v = cubicRoot from this u.word.length u rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = cubicRoot := CubicTreeVertex.ext (List.eq_nil_of_length_eq_zero hv)
    exact ⟨SimpleGraph.Iso.refl, hv0⟩
  | succ k ih =>
    intro v hv
    have hne : v.word ≠ [] := fun h ↦ by simp [h] at hv
    let w := v.word.dropLast
    let c := v.word.getLast hne
    have hwc : v.word = w ++ [c] := (List.dropLast_append_getLast hne).symm
    have hred_wc : isReducedWord (w ++ [c]) = true := hwc ▸ v.reduced
    have hstep : (stepAut c v).word = w := by
      change mulRightWord c v.word = w
      rw [hwc]
      exact mulRightWord_append_singleton c w hred_wc
    have hlen_w : (stepAut c v).word.length = k := by
      rw [hstep]
      have := congrArg List.length hwc
      simp at this
      omega
    obtain ⟨e, he⟩ := ih (stepAut c v) hlen_w
    exact ⟨(stepAut c).trans e, by simpa using he⟩

/-- Walk from any vertex `u` to `cubicRoot` of length `u.word.length`. -/
private theorem exists_walk_to_root (u : CubicTreeVertex) :
    ∃ p : infCubicTree.Walk u cubicRoot, p.length = u.word.length := by
  suffices ∀ n : ℕ, ∀ v : CubicTreeVertex, v.word.length = n →
      ∃ p : infCubicTree.Walk v cubicRoot, p.length = n from this u.word.length u rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = cubicRoot := CubicTreeVertex.ext (List.eq_nil_of_length_eq_zero hv)
    subst hv0
    exact ⟨Walk.nil, rfl⟩
  | succ k ih =>
    intro v hv
    cases hw : v.word with
    | nil => simp [hw] at hv
    | cons a l =>
      have hl_red : isReducedWord l = true := isReducedWord_tail (hw ▸ v.reduced)
      let p0 : CubicTreeVertex := ⟨l, hl_red⟩
      have hadj : infCubicTree.Adj v p0 := Or.inl ⟨a, hw⟩
      have hl_len : p0.word.length = k := by simpa [hw, p0] using hv
      obtain ⟨q, hq⟩ := ih p0 hl_len
      exact ⟨Walk.cons hadj q, by simp [hq]⟩

/-- Every edge of $T_3$ changes word length by $\pm 1$. -/
private theorem adj_word_length {u v : CubicTreeVertex} (h : infCubicTree.Adj u v) :
    u.word.length = v.word.length + 1 ∨ v.word.length = u.word.length + 1 := by
  rcases h with ⟨a, h⟩ | ⟨a, h⟩
  · left; simp [h]
  · right; simp [h]

/-- Along any walk in $T_3$, word length changes by at most the walk length. -/
private theorem word_length_le_add_walk_length {u v : CubicTreeVertex}
    (p : infCubicTree.Walk u v) :
    v.word.length ≤ u.word.length + p.length ∧ u.word.length ≤ v.word.length + p.length := by
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    have hstep := adj_word_length hadj
    simp only [Walk.length_cons]
    omega

/-- Exact extended distance from `cubicRoot` in $T_3$: $\mathrm{edist}(\mathrm{root}, u) = |u|$. -/
theorem infCubicTree_edist_root (u : CubicTreeVertex) :
    infCubicTree.edist cubicRoot u = u.word.length := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_walk_to_root u
    rw [SimpleGraph.edist_comm]
    calc infCubicTree.edist u cubicRoot ≤ p.length := SimpleGraph.edist_le p
      _ = u.word.length := by rw [hp]
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    have hlen := (word_length_le_add_walk_length p).1
    simp only [cubicRoot, List.length_nil, zero_add] at hlen
    dsimp only
    exact_mod_cast hlen

/-- $T_3$ is a tree (connected and acyclic). -/
theorem infCubicTree_isTree : infCubicTree.IsTree := by
  have hconn : infCubicTree.Connected :=
    { preconnected := fun u v ↦ by
        obtain ⟨p, _⟩ := exists_walk_to_root u
        obtain ⟨q, _⟩ := exists_walk_to_root v
        exact ⟨p.append q.reverse⟩
      nonempty := ⟨cubicRoot⟩ }
  refine ⟨hconn, fun v c hc ↦ ?_⟩
  -- Pick a vertex u ∈ c.support maximizing word length, rotate c to start at u.
  obtain ⟨u, hu_mem_f, hu_max_f⟩ :=
    Finset.exists_max_image c.support.toFinset (fun x ↦ x.word.length)
      ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hu_mem : u ∈ c.support := List.mem_toFinset.mp hu_mem_f
  have hu_max : ∀ x ∈ c.support, x.word.length ≤ u.word.length :=
    fun x hx ↦ hu_max_f x (List.mem_toFinset.mpr hx)
  let c' := c.rotate u hu_mem
  have hc' : c'.IsCycle := hc.rotate hu_mem
  have hsupp : ∀ x ∈ c'.support, x.word.length ≤ u.word.length := fun x hx ↦
    hu_max x ((Walk.mem_support_rotate_iff c u hu_mem).mp hx)
  have hlen3 : 3 ≤ c'.length := hc'.three_le_length
  let x := c'.getVert 1
  let w := c'.getVert (c'.length - 1)
  have hux : infCubicTree.Adj u x := by
    have h := c'.adj_getVert_succ (i := 0) (by omega)
    simpa [x] using h
  have hwu : infCubicTree.Adj w u := by
    have h := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
    have hlast : c'.getVert (c'.length - 1 + 1) = u := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ c'.length), Walk.getVert_length]
    simpa [w, hlast] using h
  have hx_mem : x ∈ c'.support := Walk.getVert_mem_support c' 1
  have hw_mem : w ∈ c'.support := Walk.getVert_mem_support c' (c'.length - 1)
  have hx_le : x.word.length ≤ u.word.length := hsupp x hx_mem
  have hw_le : w.word.length ≤ u.word.length := hsupp w hw_mem
  have hx_tail : x.word = u.word.tail := by
    rcases hux with ⟨a, h⟩ | ⟨a, h⟩
    · simp [h]
    · have := congrArg List.length h; simp at this; omega
  have hw_tail : w.word = u.word.tail := by
    rcases hwu.symm with ⟨a, h⟩ | ⟨a, h⟩
    · simp [h]
    · have := congrArg List.length h; simp at this; omega
  have hxw : x = w := CubicTreeVertex.ext (hx_tail.trans hw_tail.symm)
  -- In a cycle of length ≥ 3, getVert 1 ≠ getVert (length - 1) because support.tail is Nodup.
  have hnodup : c'.support.tail.Nodup := hc'.support_nodup
  have htail_len : c'.support.tail.length = c'.length := by simp
  have h1_lt : 0 < c'.support.tail.length := by omega
  have h2_lt : c'.length - 2 < c'.support.tail.length := by omega
  have hget1 : c'.support.tail[0] = x := by
    rw [List.getElem_tail]
    exact Walk.getVert_eq_support_getElem c' (by omega) |>.symm
  have hget2 : c'.support.tail[c'.length - 2] = w := by
    rw [List.getElem_tail]
    have hidx : c'.length - 2 + 1 = c'.length - 1 := by omega
    simp only [hidx]
    exact Walk.getVert_eq_support_getElem c' (by omega) |>.symm
  have hidx_eq := (List.Nodup.getElem_inj_iff hnodup).mp (hget1.trans (hxw.trans hget2.symm))
  omega

/-- The two children of a non-root vertex `a :: l` are `(a + 1) :: a :: l` and `(a + 2) :: a :: l`
(totalized at `cubicRoot`). -/
def childL (u : CubicTreeVertex) : CubicTreeVertex :=
  match hu : u.word with
  | [] => ⟨[0], rfl⟩
  | a :: l =>
    ⟨(a + 1) :: a :: l,
      isReducedWord_cons_of_ne (by fin_cases a <;> decide) (hu ▸ u.reduced)⟩

/-- Second (right) child of a vertex in $T_3$ away from the root. -/
def childR (u : CubicTreeVertex) : CubicTreeVertex :=
  match hu : u.word with
  | [] => ⟨[1], rfl⟩
  | a :: l =>
    ⟨(a + 2) :: a :: l,
      isReducedWord_cons_of_ne (by fin_cases a <;> decide) (hu ▸ u.reduced)⟩

/-- Parent of a vertex in $T_3$ toward the root (fixing `cubicRoot`). -/
def parentV (u : CubicTreeVertex) : CubicTreeVertex :=
  match hu : u.word with
  | [] => cubicRoot
  | _ :: l => ⟨l, isReducedWord_tail (hu ▸ u.reduced)⟩

theorem childL_word {u : CubicTreeVertex} {a : Fin 3} {l : List (Fin 3)}
    (hu : u.word = a :: l) : (childL u).word = (a + 1) :: a :: l := by
  unfold childL; split <;> simp_all

theorem childR_word {u : CubicTreeVertex} {a : Fin 3} {l : List (Fin 3)}
    (hu : u.word = a :: l) : (childR u).word = (a + 2) :: a :: l := by
  unfold childR; split <;> simp_all

theorem parentV_word {u : CubicTreeVertex} {a : Fin 3} {l : List (Fin 3)}
    (hu : u.word = a :: l) : (parentV u).word = l := by
  unfold parentV; split <;> simp_all

theorem adj_childL {u : CubicTreeVertex} (hu : u.word ≠ []) :
    infCubicTree.Adj u (childL u) := by
  cases h : u.word with
  | nil => exact absurd h hu
  | cons a l => exact Or.inr ⟨a + 1, by rw [childL_word h, h]⟩

theorem adj_childR {u : CubicTreeVertex} (hu : u.word ≠ []) :
    infCubicTree.Adj u (childR u) := by
  cases h : u.word with
  | nil => exact absurd h hu
  | cons a l => exact Or.inr ⟨a + 2, by rw [childR_word h, h]⟩

theorem adj_parentV {u : CubicTreeVertex} (hu : u.word ≠ []) :
    infCubicTree.Adj u (parentV u) := by
  cases h : u.word with
  | nil => exact absurd h hu
  | cons a l => exact Or.inl ⟨a, by rw [parentV_word h, h]⟩

private theorem neighborSet_root :
    infCubicTree.neighborSet cubicRoot = {⟨[0], rfl⟩, ⟨[1], rfl⟩, ⟨[2], rfl⟩} := by
  ext v
  simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    infCubicTree, cubicRoot, CubicTreeVertex.ext_iff]
  constructor
  · rintro (⟨a, h⟩ | ⟨a, h⟩)
    · simp at h
    · fin_cases a <;> simp [h]
  · rintro (h | h | h)
    · exact Or.inr ⟨0, h⟩
    · exact Or.inr ⟨1, h⟩
    · exact Or.inr ⟨2, h⟩

private theorem neighborSet_nonroot {u : CubicTreeVertex} (hu : u.word ≠ []) :
    infCubicTree.neighborSet u = {parentV u, childL u, childR u} := by
  cases h : u.word with
  | nil => exact absurd h hu
  | cons a l =>
    ext v
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
      CubicTreeVertex.ext_iff, parentV_word h, childL_word h, childR_word h]
    constructor
    · rintro (⟨b, h1⟩ | ⟨b, h1⟩)
      · rw [h] at h1
        exact Or.inl (List.cons.inj h1).2.symm
      · rw [h] at h1
        have hba : b ≠ a := by
          have hr := h1 ▸ v.reduced
          simp only [isReducedWord, Bool.and_eq_true, decide_eq_true_eq] at hr
          exact hr.1
        have hcases : b = a + 1 ∨ b = a + 2 := by fin_cases a <;> fin_cases b <;> simp_all
        rcases hcases with rfl | rfl
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
    · rintro (h1 | h1 | h1)
      · exact Or.inl ⟨a, by rw [h, h1]⟩
      · exact Or.inr ⟨a + 1, by rw [h1, h]⟩
      · exact Or.inr ⟨a + 2, by rw [h1, h]⟩

/-- $T_3$ is $3$-regular (`IsCubic`). -/
theorem infCubicTree_isCubic : IsCubic infCubicTree := by
  intro u
  by_cases hu : u.word = []
  · have hu0 : u = cubicRoot := CubicTreeVertex.ext hu
    subst hu0
    rw [neighborSet_root]
    have h01 : (⟨[0], rfl⟩ : CubicTreeVertex) ≠ ⟨[1], rfl⟩ := by decide
    have h02 : (⟨[0], rfl⟩ : CubicTreeVertex) ≠ ⟨[2], rfl⟩ := by decide
    have h12 : (⟨[1], rfl⟩ : CubicTreeVertex) ≠ ⟨[2], rfl⟩ := by decide
    rw [Set.encard_insert_of_notMem (by simp [h01, h02]),
      Set.encard_insert_of_notMem (by simp [h12]), Set.encard_singleton]
    rfl
  · rw [neighborSet_nonroot hu]
    cases h : u.word with
    | nil => exact absurd h hu
    | cons a l =>
      have hp1 : parentV u ≠ childL u := fun heq ↦ by
        have := congrArg (fun x ↦ x.word.length) heq
        simp [parentV_word h, childL_word h] at this
        omega
      have hp2 : parentV u ≠ childR u := fun heq ↦ by
        have := congrArg (fun x ↦ x.word.length) heq
        simp [parentV_word h, childR_word h] at this
        omega
      have h12 : childL u ≠ childR u := fun heq ↦ by
        have := congrArg CubicTreeVertex.word heq
        rw [childL_word h, childR_word h] at this
        have ha : a + 1 = a + 2 := (List.cons.inj this).1
        fin_cases a <;> simp at ha
      rw [Set.encard_insert_of_notMem (by simp [hp1, hp2]),
        Set.encard_insert_of_notMem (by simp [h12]), Set.encard_singleton]
      rfl

/-! ### 3. Spheres, Balls, and Cardinality in $T_3$ -/

/-- The finite sphere $S_r$ of vertices at distance `r` from `cubicRoot` in $T_3$. -/
def sphereFinset : ℕ → Finset CubicTreeVertex
  | 0 => {cubicRoot}
  | 1 => {⟨[0], rfl⟩, ⟨[1], rfl⟩, ⟨[2], rfl⟩}
  | r + 2 => (sphereFinset (r + 1)).image childL ∪ (sphereFinset (r + 1)).image childR

theorem mem_sphereFinset :
    ∀ (r : ℕ) (u : CubicTreeVertex), u ∈ sphereFinset r ↔ u.word.length = r
  | 0, u => by
    simp only [sphereFinset, Finset.mem_singleton, CubicTreeVertex.ext_iff, cubicRoot,
      List.length_eq_zero_iff]
  | 1, u => by
    simp only [sphereFinset, Finset.mem_insert, Finset.mem_singleton, CubicTreeVertex.ext_iff]
    constructor
    · rintro (h | h | h) <;> simp [h]
    · intro hlen
      cases hw : u.word with
      | nil => simp [hw] at hlen
      | cons a l =>
        have hl : l = [] := by simpa [hw] using hlen
        subst hl
        fin_cases a <;> simp
  | r + 2, u => by
    simp only [sphereFinset, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · have hlen := (mem_sphereFinset (r + 1) v).mp hv
        cases hvw : v.word with
        | nil => simp [hvw] at hlen
        | cons a l => rw [childL_word hvw]; simp [hvw] at hlen; simp; omega
      · have hlen := (mem_sphereFinset (r + 1) v).mp hv
        cases hvw : v.word with
        | nil => simp [hvw] at hlen
        | cons a l => rw [childR_word hvw]; simp [hvw] at hlen; simp; omega
    · intro hlen
      cases hw : u.word with
      | nil => simp [hw] at hlen
      | cons b tl =>
        cases htl : tl with
        | nil => simp [hw, htl] at hlen
        | cons a l =>
          have hwu : u.word = b :: a :: l := hw.trans (congrArg (b :: ·) htl)
          have hred := hwu ▸ u.reduced
          simp only [isReducedWord, Bool.and_eq_true, decide_eq_true_eq] at hred
          let v : CubicTreeVertex := ⟨a :: l, hred.2⟩
          have hv : v ∈ sphereFinset (r + 1) := by
            rw [mem_sphereFinset]; simp [hw, htl] at hlen; simpa [v] using hlen
          have hcases : b = a + 1 ∨ b = a + 2 := by
            have hba : b ≠ a := hred.1
            fin_cases a <;> fin_cases b <;> first | exact absurd rfl hba | decide
          rcases hcases with rfl | rfl
          · left
            refine ⟨v, hv, CubicTreeVertex.ext ?_⟩
            rw [childL_word (show v.word = a :: l from rfl), hw, htl]
          · right
            refine ⟨v, hv, CubicTreeVertex.ext ?_⟩
            rw [childR_word (show v.word = a :: l from rfl), hw, htl]

private theorem sphereFinset_succ_word_cons {r : ℕ} {u : CubicTreeVertex}
    (hu : u ∈ sphereFinset (r + 1)) : ∃ a l, u.word = a :: l := by
  have hlu := (mem_sphereFinset (r + 1) u).mp hu
  cases h : u.word with
  | nil => simp [h] at hlu
  | cons a l => exact ⟨a, l, rfl⟩

theorem childL_injOn_sphere (r : ℕ) :
    Set.InjOn childL (sphereFinset (r + 1) : Set CubicTreeVertex) := by
  intro u hu v hv heq
  obtain ⟨a, l₁, h1⟩ := sphereFinset_succ_word_cons hu
  obtain ⟨b, l₂, h2⟩ := sphereFinset_succ_word_cons hv
  have hw := congrArg CubicTreeVertex.word heq
  rw [childL_word h1, childL_word h2] at hw
  exact CubicTreeVertex.ext (by rw [h1, h2]; exact (List.cons.inj hw).2)

theorem childR_injOn_sphere (r : ℕ) :
    Set.InjOn childR (sphereFinset (r + 1) : Set CubicTreeVertex) := by
  intro u hu v hv heq
  obtain ⟨a, l₁, h1⟩ := sphereFinset_succ_word_cons hu
  obtain ⟨b, l₂, h2⟩ := sphereFinset_succ_word_cons hv
  have hw := congrArg CubicTreeVertex.word heq
  rw [childR_word h1, childR_word h2] at hw
  exact CubicTreeVertex.ext (by rw [h1, h2]; exact (List.cons.inj hw).2)

private theorem disjoint_image_childL_childR (r : ℕ) :
    Disjoint ((sphereFinset (r + 1)).image childL) ((sphereFinset (r + 1)).image childR) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw1
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hw2
  obtain ⟨a, l₁, h1⟩ := sphereFinset_succ_word_cons hu
  obtain ⟨b, l₂, h2⟩ := sphereFinset_succ_word_cons hv
  have hw := congrArg CubicTreeVertex.word heq
  rw [childR_word h2, childL_word h1] at hw
  obtain ⟨hhead, htail⟩ := List.cons.inj hw
  have hab : b = a := (List.cons.inj htail).1
  subst hab
  fin_cases b <;> simp at hhead

theorem sum_sphereFinset_succ_succ (r : ℕ) (f : CubicTreeVertex → ℝ) :
    ∑ u ∈ sphereFinset (r + 2), f u =
      ∑ u ∈ sphereFinset (r + 1), (f (childL u) + f (childR u)) := by
  rw [sphereFinset, Finset.sum_union (disjoint_image_childL_childR r),
    Finset.sum_image (fun x hx y hy h ↦ childL_injOn_sphere r hx hy h),
    Finset.sum_image (fun x hx y hy h ↦ childR_injOn_sphere r hx hy h),
    Finset.sum_add_distrib]

theorem card_sphereFinset_succ : ∀ r : ℕ, (sphereFinset (r + 1)).card = 3 * 2 ^ r
  | 0 => by decide
  | r + 1 => by
    rw [sphereFinset, Finset.card_union_of_disjoint (disjoint_image_childL_childR r),
      Finset.card_image_of_injOn (childL_injOn_sphere r),
      Finset.card_image_of_injOn (childR_injOn_sphere r),
      card_sphereFinset_succ r]
    ring

/-- The finite closed ball $B_R[\mathrm{root}]$ in $T_3$. -/
@[expose]
def ballFinset (R : ℕ) : Finset CubicTreeVertex :=
  (Finset.range (R + 1)).biUnion sphereFinset

/-- `ballFinset R` is the disjoint union of spheres `sphereFinset r` for `r ≤ R`. -/
theorem ballFinset_eq_biUnion (R : ℕ) :
    ballFinset R = (Finset.range (R + 1)).biUnion sphereFinset := rfl

private theorem mem_ballFinset (R : ℕ) (u : CubicTreeVertex) :
    u ∈ ballFinset R ↔ u.word.length ≤ R := by
  simp only [ballFinset, Finset.mem_biUnion, Finset.mem_range, mem_sphereFinset]
  constructor
  · rintro ⟨r, hr, rfl⟩; omega
  · intro h; exact ⟨u.word.length, by omega, rfl⟩

theorem coe_ballFinset_eq_closedBallSet (R : ℕ) :
    (ballFinset R : Set CubicTreeVertex) = closedBallSet infCubicTree cubicRoot R := by
  ext u
  rw [Finset.mem_coe, mem_ballFinset, mem_closedBallSet, infCubicTree_edist_root, Nat.cast_le]

theorem pairwiseDisjoint_sphereFinset :
    Pairwise (Function.onFun Disjoint sphereFinset) := by
  intro r₁ r₂ hne
  change Disjoint (sphereFinset r₁) (sphereFinset r₂)
  rw [Finset.disjoint_left]
  intro u h1 h2
  rw [mem_sphereFinset] at h1 h2
  exact hne (h1.symm.trans h2)

theorem card_ballFinset_add_two : ∀ R : ℕ, (ballFinset R).card + 2 = 3 * 2 ^ R
  | 0 => by decide
  | R + 1 => by
    have hdisj : ((Finset.range (R + 2)) : Set ℕ).PairwiseDisjoint sphereFinset :=
      fun _ _ _ _ hne ↦ pairwiseDisjoint_sphereFinset hne
    have hdisj' : ((Finset.range (R + 1)) : Set ℕ).PairwiseDisjoint sphereFinset :=
      fun _ _ _ _ hne ↦ pairwiseDisjoint_sphereFinset hne
    have hball : (ballFinset (R + 1)).card = (ballFinset R).card + (sphereFinset (R + 1)).card := by
      unfold ballFinset
      rw [Finset.card_biUnion hdisj, Finset.card_biUnion hdisj', Finset.sum_range_succ]
    rw [hball, card_sphereFinset_succ]
    have ih := card_ballFinset_add_two R
    omega

theorem ballFinset_card_lt (R : ℕ) : (ballFinset R).card < 3 * 2 ^ R := by
  have := card_ballFinset_add_two R; omega

theorem ballFinset_card_pos (R : ℕ) : 0 < (ballFinset R).card := by
  have := card_ballFinset_add_two R
  have h1 : 1 ≤ 2 ^ R := Nat.one_le_two_pow
  omega

/-! ### 4. Lower Bound for $T_3$: Exact $12$-State Rational Bellman Potential -/

private theorem toNat_add_toNat_lt_three (a b : Bool) : a.toNat + b.toNat < 3 := by
  cases a <;> cases b <;> decide

/-- The exact $12$-state rational Bellman potential $\phi(p_S, v_S, o_S)$ on $T_3$, taking values
in $\{-3/7, -1/7, 0, 3/7, 6/7\}$. -/
private noncomputable def phiVal (pS vS : Bool) (oS : Fin 3) : ℝ :=
  match pS, vS with
  | false, false => -1 / 7
  | false, true => if oS.val = 0 then 6 / 7 else 3 / 7
  | true, false => if oS.val = 0 then -1 / 7 else -3 / 7
  | true, true => if oS.val = 2 then 0 else 3 / 7

private theorem abs_phiVal_le_one (pS vS : Bool) (oS : Fin 3) : |phiVal pS vS oS| ≤ 1 := by
  fin_cases pS <;> fin_cases vS <;> fin_cases oS <;> simp [phiVal] <;> norm_num

/-- All $21$ RED:IC-valid local transitions satisfy the exact Bellman inequality
$1_{v \in S} + \frac{1}{2}(\phi(c_1) + \phi(c_2)) \ge \frac{4}{7} + \phi(v)$. -/
private theorem bellman_table (pS vS c1S c2S : Bool) (oS : Fin 3)
    (hv : 2 ≤ pS.toNat + vS.toNat + c1S.toNat + c2S.toNat)
    (hp : 2 ≤ oS.val + pS.toNat + vS.toNat)
    (hpv : 2 ≤ oS.val + c1S.toNat + c2S.toNat) :
    (4 : ℝ) / 7 + phiVal pS vS oS ≤
      (if vS then (1 : ℝ) else 0) +
        (1 / 2 : ℝ) * (phiVal vS c1S ⟨pS.toNat + c2S.toNat, toNat_add_toNat_lt_three pS c2S⟩ +
          phiVal vS c2S ⟨pS.toNat + c1S.toNat, toNat_add_toNat_lt_three pS c1S⟩) := by
  fin_cases pS <;> fin_cases vS <;> fin_cases oS <;> fin_cases c1S <;> fin_cases c2S <;>
    simp_all [phiVal] <;> norm_num

/-- The two neighbors of `parentV u` other than `u` itself (for non-root `u`). -/
@[expose]
def otherParentNbrs (u : CubicTreeVertex) : CubicTreeVertex × CubicTreeVertex :=
  match hu : u.word with
  | [] => (cubicRoot, cubicRoot)
  | [a] => (⟨[a + 1], rfl⟩, ⟨[a + 2], rfl⟩)
  | a :: b :: l =>
    let p : CubicTreeVertex := ⟨b :: l, isReducedWord_tail (hu ▸ u.reduced)⟩
    let gp : CubicTreeVertex := ⟨l, isReducedWord_tail p.reduced⟩
    let c : Fin 3 := -(a + b)
    have hcb : c ≠ b := by
      have hab : a ≠ b := by
        have hr := hu ▸ u.reduced
        simp only [isReducedWord, Bool.and_eq_true, decide_eq_true_eq] at hr
        exact hr.1
      dsimp only [c]
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
    let sib : CubicTreeVertex := ⟨c :: b :: l, isReducedWord_cons_of_ne hcb p.reduced⟩
    (gp, sib)

/-- Value of `otherParentNbrs` on a depth-$1$ vertex `[a]`. -/
theorem otherParentNbrs_singleton {u : CubicTreeVertex} {a : Fin 3} (hu : u.word = [a]) :
    otherParentNbrs u = (⟨[a + 1], rfl⟩, ⟨[a + 2], rfl⟩) := by
  unfold otherParentNbrs
  split
  · rename_i heq'; rw [hu] at heq'; cases heq'
  · rename_i a' heq'; rw [hu] at heq'; injection heq' with ha; subst ha; rfl
  · rename_i a' b' l' heq'; rw [hu] at heq'; cases heq'

/-- Words of `otherParentNbrs` on a vertex of depth $\ge 2$. -/
theorem otherParentNbrs_cons_cons_word {u : CubicTreeVertex} {a b : Fin 3} {l : List (Fin 3)}
    (hu : u.word = a :: b :: l) :
    (otherParentNbrs u).1.word = l ∧ (otherParentNbrs u).2.word = (-(a + b)) :: b :: l := by
  unfold otherParentNbrs
  split
  · rename_i heq'; rw [hu] at heq'; cases heq'
  · rename_i a' heq'; rw [hu] at heq'; cases heq'
  · rename_i a' b' l' heq'
    rw [hu] at heq'
    injection heq' with ha htl
    injection htl with hb hl
    subst ha; subst hb; subst hl
    exact ⟨rfl, rfl⟩

theorem otherParentNbrs_spec {u : CubicTreeVertex} (hu : u.word ≠ []) :
    let (x, y) := otherParentNbrs u
    x ≠ y ∧ x ≠ u ∧ y ≠ u ∧ x ≠ parentV u ∧ y ≠ parentV u ∧
      infCubicTree.neighborSet (parentV u) = {u, x, y} := by
  cases h : u.word with
  | nil => exact absurd h hu
  | cons a tl =>
    cases htl : tl with
    | nil =>
      have hp : parentV u = cubicRoot := CubicTreeVertex.ext (by rw [parentV_word h, htl]; rfl)
      have hoth : otherParentNbrs u = (⟨[a + 1], rfl⟩, ⟨[a + 2], rfl⟩) := by
        unfold otherParentNbrs; split <;> simp_all
      rw [hoth, hp, neighborSet_root]
      have hu_eq : u = ⟨[a], rfl⟩ := CubicTreeVertex.ext (by rw [h, htl])
      subst hu_eq
      fin_cases a <;>
      · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
        ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    | cons b l =>
      have hwu : u.word = a :: b :: l := h.trans (congrArg (a :: ·) htl)
      have hab : a ≠ b := by
        have hr := hwu ▸ u.reduced
        simp only [isReducedWord, Bool.and_eq_true, decide_eq_true_eq] at hr
        exact hr.1
      have hp_word : (parentV u).word = b :: l := by rw [parentV_word h, htl]
      have hp_ne : (parentV u).word ≠ [] := by rw [hp_word]; simp
      let gp : CubicTreeVertex := ⟨l, isReducedWord_tail (isReducedWord_tail (hwu ▸ u.reduced))⟩
      let sib : CubicTreeVertex :=
        ⟨(-(a + b)) :: b :: l,
          isReducedWord_cons_of_ne
            (by fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide)
            (isReducedWord_tail (hwu ▸ u.reduced))⟩
      have hoth_eq : otherParentNbrs u = (gp, sib) := by
        unfold otherParentNbrs
        split
        · rename_i heq'; rw [hwu] at heq'; cases heq'
        · rename_i a' heq'; rw [hwu] at heq'; cases heq'
        · rename_i a' b' l' heq'
          rw [hwu] at heq'
          injection heq' with ha h1
          injection h1 with hb hl
          subst ha; subst hb; subst hl
          rfl
      rw [hoth_eq, neighborSet_nonroot hp_ne]
      dsimp only
      have hne_u_gp : gp ≠ u := fun heq ↦ by
        have := congrArg (fun z ↦ z.word.length) heq; simp [gp, h, htl] at this; omega
      have hne_gp_sib : gp ≠ sib := fun heq ↦ by
        have := congrArg (fun z ↦ z.word.length) heq; simp [gp, sib] at this; omega
      have hne_sib_u : sib ≠ u := fun heq ↦ by
        have := congrArg CubicTreeVertex.word heq
        rw [h, htl] at this
        have ha : -(a + b) = a := (List.cons.inj this).1
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact absurd ha (by decide)
      have hne_gp_p : gp ≠ parentV u := fun heq ↦ by
        have := congrArg (fun z ↦ z.word.length) heq; simp [gp, hp_word] at this
      have hne_sib_p : sib ≠ parentV u := fun heq ↦ by
        have := congrArg (fun z ↦ z.word.length) heq; simp [sib, hp_word] at this
      refine ⟨hne_gp_sib, hne_u_gp, hne_sib_u, hne_gp_p, hne_sib_p, ?_⟩
      ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, CubicTreeVertex.ext_iff,
        parentV_word hp_word, childL_word hp_word, childR_word hp_word, h, htl, gp, sib]
      have hpair : (a = b + 1 ∧ -(a + b) = b + 2) ∨ (a = b + 2 ∧ -(a + b) = b + 1) := by
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1] <;> tauto

theorem otherParentNbrs_childL {u : CubicTreeVertex} (hu : u.word ≠ []) :
    otherParentNbrs (childL u) = (parentV u, childR u) := by
  cases h : u.word with
  | nil => exact absurd h hu
  | cons a l =>
    have hcl := childL_word h
    have hcr := childR_word h
    have hp := parentV_word h
    have heq : -(a + 1 + a) = a + 2 := by fin_cases a <;> decide
    unfold otherParentNbrs
    split <;> simp_all [CubicTreeVertex.ext_iff]

theorem otherParentNbrs_childR {u : CubicTreeVertex} (hu : u.word ≠ []) :
    otherParentNbrs (childR u) = (parentV u, childL u) := by
  cases h : u.word with
  | nil => exact absurd h hu
  | cons a l =>
    have hcl := childL_word h
    have hcr := childR_word h
    have hp := parentV_word h
    have heq : -(a + 2 + a) = a + 1 := by fin_cases a <;> decide
    unfold otherParentNbrs
    split <;> simp_all [CubicTreeVertex.ext_iff]

theorem parentV_childL {u : CubicTreeVertex} (hu : u.word ≠ []) :
    parentV (childL u) = u := by
  cases h : u.word with
  | nil => exact absurd h hu
  | cons a l => exact CubicTreeVertex.ext (by rw [parentV_word (childL_word h), h])

theorem parentV_childR {u : CubicTreeVertex} (hu : u.word ≠ []) :
    parentV (childR u) = u := by
  cases h : u.word with
  | nil => exact absurd h hu
  | cons a l => exact CubicTreeVertex.ext (by rw [parentV_word (childR_word h), h])

/-- Vertex potential $\phi_S(u)$ for any non-root vertex $u$ in $T_3$. -/
private noncomputable def vertexPhi (S : Set CubicTreeVertex) [DecidablePred (· ∈ S)]
    (u : CubicTreeVertex) : ℝ :=
  let pS := decide (parentV u ∈ S)
  let vS := decide (u ∈ S)
  let (x, y) := otherParentNbrs u
  let oS : Fin 3 := ⟨(decide (x ∈ S)).toNat + (decide (y ∈ S)).toNat,
    toNat_add_toNat_lt_three _ _⟩
  phiVal pS vS oS

private theorem abs_vertexPhi_le_one (S : Set CubicTreeVertex) [DecidablePred (· ∈ S)]
    (u : CubicTreeVertex) :
    |vertexPhi S u| ≤ 1 := by
  unfold vertexPhi; exact abs_phiVal_le_one _ _ _

/-- Pointwise Bellman step inequality on every non-root vertex of $T_3$. -/
private theorem bellman_vertex {S : Set CubicTreeVertex} [DecidablePred (· ∈ S)]
    (hS : IsRedundantIdentifyingCode infCubicTree S)
    {u : CubicTreeVertex} (hu : u.word ≠ []) :
    (4 : ℝ) / 7 + vertexPhi S u ≤
      (if u ∈ S then (1 : ℝ) else 0) +
        (1 / 2 : ℝ) * (vertexPhi S (childL u) + vertexPhi S (childR u)) := by
  classical
  set p := parentV u
  set c1 := childL u
  set c2 := childR u
  obtain ⟨x, y, hxy_eq⟩ : ∃ x y, otherParentNbrs u = (x, y) :=
    ⟨(otherParentNbrs u).1, (otherParentNbrs u).2, rfl⟩
  have hoth := otherParentNbrs_spec hu
  rw [hxy_eq] at hoth
  obtain ⟨hxy, hxu, hyu, hxp, hyp, hnp⟩ := hoth
  have hnu := neighborSet_nonroot hu
  -- Distinctness of {u, p, c1, c2}
  have hp_ne_u : p ≠ u := (adj_parentV hu).ne.symm
  have hc1_ne_u : c1 ≠ u := (adj_childL hu).ne.symm
  have hc2_ne_u : c2 ≠ u := (adj_childR hu).ne.symm
  have hc1_ne_p : c1 ≠ p := fun heq ↦ by
    cases h : u.word with
    | nil => exact absurd h hu
    | cons a l =>
      have := congrArg (fun z ↦ z.word.length) heq
      simp [c1, p, childL_word h, parentV_word h] at this
      omega
  have hc2_ne_p : c2 ≠ p := fun heq ↦ by
    cases h : u.word with
    | nil => exact absurd h hu
    | cons a l =>
      have := congrArg (fun z ↦ z.word.length) heq
      simp [c2, p, childR_word h, parentV_word h] at this
      omega
  have hc1_ne_c2 : c1 ≠ c2 := fun heq ↦ by
    cases h : u.word with
    | nil => exact absurd h hu
    | cons a l =>
      have := congrArg CubicTreeVertex.word heq
      rw [childL_word h, childR_word h] at this
      have ha : a + 1 = a + 2 := (List.cons.inj this).1
      fin_cases a <;> simp at ha
  -- Helper: cardinality of a 4-element subset intersected with S bounded by sum of toNats
  have hcount_le : ∀ (A : Set CubicTreeVertex) (a b c d : CubicTreeVertex),
      A ⊆ {a, b, c, d} →
      (A ∩ S).encard ≤
        ((decide (a ∈ S)).toNat + (decide (b ∈ S)).toNat +
         (decide (c ∈ S)).toNat + (decide (d ∈ S)).toNat : ℕ) := by
    intro A a b c d hsub
    have hfin : (A ∩ S).Finite := (Set.toFinite ({a, b, c, d} : Set CubicTreeVertex)).subset
      (Set.inter_subset_left.trans hsub)
    rw [← hfin.cast_ncard_eq]
    refine Nat.cast_le.mpr ?_
    have hsubF : hfin.toFinset ⊆ ({a, b, c, d} : Finset CubicTreeVertex).filter (· ∈ S) := by
      intro z hz
      rcases hfin.mem_toFinset.mp hz with ⟨hzA, hzS⟩
      exact Finset.mem_filter.mpr ⟨by simpa using hsub hzA, hzS⟩
    have hcard_le : hfin.toFinset.card ≤
        (decide (a ∈ S)).toNat + (decide (b ∈ S)).toNat +
        (decide (c ∈ S)).toNat + (decide (d ∈ S)).toNat := by
      calc hfin.toFinset.card
          ≤ (({a, b, c, d} : Finset CubicTreeVertex).filter (· ∈ S)).card :=
            Finset.card_le_card hsubF
        _ ≤ (({a} : Finset CubicTreeVertex).filter (· ∈ S)).card +
            (({b} : Finset CubicTreeVertex).filter (· ∈ S)).card +
            (({c} : Finset CubicTreeVertex).filter (· ∈ S)).card +
            (({d} : Finset CubicTreeVertex).filter (· ∈ S)).card := by
            have hu1 : ({a, b, c, d} : Finset CubicTreeVertex) =
                {a} ∪ ({b} ∪ ({c} ∪ {d})) := by
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rw [hu1, Finset.filter_union, Finset.filter_union, Finset.filter_union]
            have := Finset.card_union_le (({a} : Finset CubicTreeVertex).filter (· ∈ S))
              ((({b} ∪ ({c} ∪ {d})) : Finset CubicTreeVertex).filter (· ∈ S))
            have := Finset.card_union_le (({b} : Finset CubicTreeVertex).filter (· ∈ S))
              ((({c} ∪ {d}) : Finset CubicTreeVertex).filter (· ∈ S))
            have := Finset.card_union_le (({c} : Finset CubicTreeVertex).filter (· ∈ S))
              (({d} : Finset CubicTreeVertex).filter (· ∈ S))
            simp only [Finset.filter_union] at *
            omega
        _ = (decide (a ∈ S)).toNat + (decide (b ∈ S)).toNat +
            (decide (c ∈ S)).toNat + (decide (d ∈ S)).toNat := by
            have h1 : ∀ z : CubicTreeVertex, (({z} : Finset CubicTreeVertex).filter (· ∈ S)).card =
                (decide (z ∈ S)).toNat := fun z ↦ by
              by_cases hz : z ∈ S <;> simp [Finset.filter_singleton, hz]
            simp only [h1]
    rwa [← Set.ncard_eq_toFinset_card _ hfin] at hcard_le
  -- 1. 2-domination of u: pS + vS + c1S + c2S ≥ 2
  have hv_dom : 2 ≤ (decide (p ∈ S)).toNat + (decide (u ∈ S)).toNat +
      (decide (c1 ∈ S)).toNat + (decide (c2 ∈ S)).toNat := by
    have h2 := hS.two_le_dom u
    have hsub : closedNeighborSet infCubicTree u ⊆ {p, u, c1, c2} := by
      intro z hz
      rcases hz with rfl | hadj
      · simp
      · have : z ∈ ({p, c1, c2} : Set CubicTreeVertex) := hnu ▸ hadj
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; tauto
    have hle := h2.trans (hcount_le _ p u c1 c2 hsub)
    exact Nat.cast_le.mp hle
  -- 2. 2-domination of p: xS + yS + pS + vS ≥ 2
  have hp_dom : 2 ≤ ((decide (x ∈ S)).toNat + (decide (y ∈ S)).toNat) +
      (decide (p ∈ S)).toNat + (decide (u ∈ S)).toNat := by
    have h2 := hS.two_le_dom p
    have hsub : closedNeighborSet infCubicTree p ⊆ {x, y, p, u} := by
      intro z hz
      rcases hz with rfl | hadj
      · simp
      · have : z ∈ ({u, x, y} : Set CubicTreeVertex) := hnp ▸ hadj
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; tauto
    have hle := h2.trans (hcount_le _ x y p u hsub)
    have hnat : 2 ≤ (decide (x ∈ S)).toNat + (decide (y ∈ S)).toNat +
        (decide (p ∈ S)).toNat + (decide (u ∈ S)).toNat := Nat.cast_le.mp hle
    omega
  -- 3. 2-distinguishing of (p, u): xS + yS + c1S + c2S ≥ 2
  have hpv_dist : 2 ≤ ((decide (x ∈ S)).toNat + (decide (y ∈ S)).toNat) +
      (decide (c1 ∈ S)).toNat + (decide (c2 ∈ S)).toNat := by
    have h2 := hS.two_distinguished hp_ne_u
    rw [isKDistinguished_iff_le_encard, identifyingSet_symmDiff_eq] at h2
    have hsub : closedNeighborSet infCubicTree p ∆ closedNeighborSet infCubicTree u ⊆
        {x, y, c1, c2} := by
      intro z hz
      have hpu_in_p : p ∈ closedNeighborSet infCubicTree p := Or.inl rfl
      have hup_in_p : u ∈ closedNeighborSet infCubicTree p := Or.inr (adj_parentV hu).symm
      have hpu_in_u : p ∈ closedNeighborSet infCubicTree u := Or.inr (adj_parentV hu)
      have hup_in_u : u ∈ closedNeighborSet infCubicTree u := Or.inl rfl
      rcases hz with ⟨hzp, hnotu⟩ | ⟨hzu, hnotp⟩
      · rcases hzp with rfl | hadj
        · exact absurd hpu_in_u hnotu
        · have : z ∈ ({u, x, y} : Set CubicTreeVertex) := hnp ▸ hadj
          rcases this with rfl | rfl | rfl
          · exact absurd hup_in_u hnotu
          · simp
          · simp
      · rcases hzu with rfl | hadj
        · exact absurd hup_in_p hnotp
        · have : z ∈ ({p, c1, c2} : Set CubicTreeVertex) := hnu ▸ hadj
          rcases this with rfl | rfl | rfl
          · exact absurd hpu_in_p hnotp
          · simp
          · simp
    have hle := h2.trans (hcount_le _ x y c1 c2 hsub)
    have hnat : 2 ≤ (decide (x ∈ S)).toNat + (decide (y ∈ S)).toNat +
        (decide (c1 ∈ S)).toNat + (decide (c2 ∈ S)).toNat := Nat.cast_le.mp hle
    omega
  -- Apply `bellman_table`!
  have htab := bellman_table (decide (p ∈ S)) (decide (u ∈ S)) (decide (c1 ∈ S))
    (decide (c2 ∈ S)) ⟨(decide (x ∈ S)).toNat + (decide (y ∈ S)).toNat,
      toNat_add_toNat_lt_three _ _⟩ hv_dom hp_dom hpv_dist
  have hphi_u : vertexPhi S u = phiVal (decide (p ∈ S)) (decide (u ∈ S))
      ⟨(decide (x ∈ S)).toNat + (decide (y ∈ S)).toNat,
        toNat_add_toNat_lt_three _ _⟩ := by
    simp only [vertexPhi, hxy_eq, p]
  have hphi_c1 : vertexPhi S c1 = phiVal (decide (u ∈ S)) (decide (c1 ∈ S))
      ⟨(decide (p ∈ S)).toNat + (decide (c2 ∈ S)).toNat,
        toNat_add_toNat_lt_three _ _⟩ := by
    simp only [vertexPhi, c1, c2, p, parentV_childL hu, otherParentNbrs_childL hu]
  have hphi_c2 : vertexPhi S c2 = phiVal (decide (u ∈ S)) (decide (c2 ∈ S))
      ⟨(decide (p ∈ S)).toNat + (decide (c1 ∈ S)).toNat,
        toNat_add_toNat_lt_three _ _⟩ := by
    simp only [vertexPhi, c1, c2, p, parentV_childR hu, otherParentNbrs_childR hu]
  rw [hphi_u, hphi_c1, hphi_c2]
  by_cases huS : u ∈ S <;> simpa [huS] using htab

/-- Lower bound for Theorem 12 (`paper.md:259`): every RED:IC `S` on the infinite cubic tree $T_3$
has vertex density at least $\frac{4}{7}$ at `cubicRoot`. -/
private theorem four_sevenths_le_vertexDensity_infCubicTree_root {S : Set CubicTreeVertex}
    (hS : IsRedundantIdentifyingCode infCubicTree S) :
    (4 : ℝ) / 7 ≤ vertexDensity infCubicTree S cubicRoot := by
  classical
  -- Sphere density ρ(r) and average potential Φ(r) for r ≥ 1 (indexed by r - 1 : ℕ).
  let ρ : ℕ → ℝ := fun r ↦
    (∑ u ∈ sphereFinset (r + 1), if u ∈ S then (1 : ℝ) else 0) /
      ((sphereFinset (r + 1)).card : ℝ)
  let Φ : ℕ → ℝ := fun r ↦
    (∑ u ∈ sphereFinset (r + 1), vertexPhi S u) / ((sphereFinset (r + 1)).card : ℝ)
  have hcard_pos : ∀ r : ℕ, (0 : ℝ) < ((sphereFinset (r + 1)).card : ℝ) := fun r ↦ by
    rw [card_sphereFinset_succ]; positivity
  -- Telescoping sphere inequality: ρ r ≥ 4/7 + Φ r - Φ (r + 1).
  have hstep : ∀ r : ℕ, (4 : ℝ) / 7 + Φ r - Φ (r + 1) ≤ ρ r := fun r ↦ by
    have hsum : ∑ u ∈ sphereFinset (r + 1), ((4 : ℝ) / 7 + vertexPhi S u) ≤
        ∑ u ∈ sphereFinset (r + 1),
          ((if u ∈ S then (1 : ℝ) else 0) +
            (1 / 2 : ℝ) * (vertexPhi S (childL u) + vertexPhi S (childR u))) :=
      Finset.sum_le_sum fun u hu ↦ bellman_vertex hS (by
        have hlen := (mem_sphereFinset (r + 1) u).mp hu
        intro hnil; rw [hnil] at hlen; simp at hlen)
    have hlhs : ∑ u ∈ sphereFinset (r + 1), ((4 : ℝ) / 7 + vertexPhi S u) =
        ((sphereFinset (r + 1)).card : ℝ) * (4 / 7) +
          ∑ u ∈ sphereFinset (r + 1), vertexPhi S u := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hrhs : ∑ u ∈ sphereFinset (r + 1),
        ((if u ∈ S then (1 : ℝ) else 0) +
          (1 / 2 : ℝ) * (vertexPhi S (childL u) + vertexPhi S (childR u))) =
        (∑ u ∈ sphereFinset (r + 1), if u ∈ S then (1 : ℝ) else 0) +
          (1 / 2 : ℝ) * (∑ u ∈ sphereFinset (r + 2), vertexPhi S u) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sphereFinset_succ_succ]
    have hcard2 : ((sphereFinset (r + 2)).card : ℝ) = 2 * ((sphereFinset (r + 1)).card : ℝ) := by
      simp only [card_sphereFinset_succ]; push_cast; ring
    have hc_pos := hcard_pos r
    have hdiv := div_le_div_of_nonneg_right (hlhs ▸ hrhs ▸ hsum) hc_pos.le
    dsimp only [ρ, Φ]
    rw [hcard2]
    have hcalc1 : (((sphereFinset (r + 1)).card : ℝ) * (4 / 7) +
        ∑ u ∈ sphereFinset (r + 1), vertexPhi S u) / ((sphereFinset (r + 1)).card : ℝ) =
        4 / 7 + (∑ u ∈ sphereFinset (r + 1), vertexPhi S u) / ((sphereFinset (r +
          1)).card : ℝ) := by
      field_simp [hc_pos.ne']
    have hcalc2 : ((∑ u ∈ sphereFinset (r + 1), if u ∈ S then (1 : ℝ) else 0) +
        (1 / 2 : ℝ) * ∑ u ∈ sphereFinset (r + 2), vertexPhi S u) /
          ((sphereFinset (r + 1)).card : ℝ) =
        (∑ u ∈ sphereFinset (r + 1), if u ∈ S then (1 : ℝ) else 0) /
          ((sphereFinset (r + 1)).card : ℝ) +
        (∑ u ∈ sphereFinset (r + 2), vertexPhi S u) / (2 * ((sphereFinset (r + 1)).card : ℝ)) := by
      field_simp [hc_pos.ne']
    rw [hcalc1, hcalc2] at hdiv
    linarith
  have hΦ_bdd : ∀ r : ℕ, |Φ r| ≤ 1 := fun r ↦ by
    dsimp only [Φ]
    rw [abs_div, abs_of_pos (hcard_pos r), div_le_one (hcard_pos r)]
    calc |∑ u ∈ sphereFinset (r + 1), vertexPhi S u|
        ≤ ∑ u ∈ sphereFinset (r + 1), |vertexPhi S u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ sphereFinset (r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun u _ ↦ abs_vertexPhi_le_one S u
      _ = ((sphereFinset (r + 1)).card : ℝ) := by simp
  -- Telescoping sum of ρ over any N consecutive radii.
  have hsum_ρ : ∀ a N : ℕ, (N : ℝ) * (4 / 7) - 2 ≤ ∑ k ∈ Finset.range N, ρ (a + k) := by
    intro a N
    have htele : ∑ k ∈ Finset.range N, (Φ (a + k) - Φ (a + k + 1)) = Φ a - Φ (a + N) := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have : a + (m + 1) = a + m + 1 := by omega
        rw [this]; ring
    have h1 : ∑ k ∈ Finset.range N, ((4 : ℝ) / 7 + Φ (a + k) - Φ (a + k + 1)) ≤
        ∑ k ∈ Finset.range N, ρ (a + k) :=
      Finset.sum_le_sum fun k _ ↦ hstep (a + k)
    have h2 : ∑ k ∈ Finset.range N, ((4 : ℝ) / 7 + Φ (a + k) - Φ (a + k + 1)) =
        (N : ℝ) * (4 / 7) + (Φ a - Φ (a + N)) := by
      calc ∑ k ∈ Finset.range N, ((4 : ℝ) / 7 + Φ (a + k) - Φ (a + k + 1))
          = ∑ k ∈ Finset.range N, ((4 : ℝ) / 7 + (Φ (a + k) - Φ (a + k + 1))) := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (N : ℝ) * (4 / 7) + (Φ a - Φ (a + N)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, htele]
    have hba := abs_le.mp (hΦ_bdd a)
    have hbn := abs_le.mp (hΦ_bdd (a + N))
    linarith
  -- Relate ballDensityRatio at R ≥ K to the last K sphere densities.
  have hball_ge : ∀ (K R : ℕ), K ≤ R →
      ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) * ρ (R - 1 - j) ≤
        ballDensityRatio infCubicTree S cubicRoot R := by
    intro K R hKR
    have hnum_eq : ((S ∩ closedBallSet infCubicTree cubicRoot R).ncard : ℝ) =
        ∑ u ∈ ballFinset R, if u ∈ S then (1 : ℝ) else 0 := by
      rw [← coe_ballFinset_eq_closedBallSet R]
      have hset : S ∩ (ballFinset R : Set CubicTreeVertex) =
          ((ballFinset R).filter (· ∈ S) : Set CubicTreeVertex) := by
        ext u; simp [and_comm]
      rw [hset, Set.ncard_coe_finset, Finset.sum_boole]
    have hden_eq : ((closedBallSet infCubicTree cubicRoot R).ncard : ℝ) =
        ((ballFinset R).card : ℝ) := by
      rw [← coe_ballFinset_eq_closedBallSet R, Set.ncard_coe_finset]
    have hsum_ge : ∑ j ∈ Finset.range K,
        (∑ u ∈ sphereFinset (R - j), if u ∈ S then (1 : ℝ) else 0) ≤
        ∑ u ∈ ballFinset R, if u ∈ S then (1 : ℝ) else 0 := by
      have hdisj : ((Finset.range K).image (fun j ↦ R - j) : Set ℕ).PairwiseDisjoint sphereFinset :=
        fun _ _ _ _ hne ↦ pairwiseDisjoint_sphereFinset hne
      have hinj : Set.InjOn (fun j ↦ R - j) (Finset.range K : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab
        omega
      have hsub : ((Finset.range K).image (fun j ↦ R - j)).biUnion sphereFinset ⊆ ballFinset R := by
        intro u hu
        obtain ⟨r, hr, hur⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
        rw [mem_ballFinset]
        rw [mem_sphereFinset] at hur
        omega
      calc ∑ j ∈ Finset.range K, ∑ u ∈ sphereFinset (R - j), (if u ∈ S then (1 : ℝ) else 0)
          = ∑ r ∈ (Finset.range K).image (fun j ↦ R - j),
              ∑ u ∈ sphereFinset r, (if u ∈ S then (1 : ℝ) else 0) :=
            (Finset.sum_image (f := fun r ↦ ∑ u ∈ sphereFinset r, if u ∈ S then (1 : ℝ) else 0)
              (fun a ha b hb h ↦ hinj ha hb h)).symm
        _ = ∑ u ∈ ((Finset.range K).image (fun j ↦ R - j)).biUnion sphereFinset,
              (if u ∈ S then (1 : ℝ) else 0) := (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ u ∈ ballFinset R, if u ∈ S then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by split_ifs <;> norm_num
    have hden_lt : ((ballFinset R).card : ℝ) ≤ (3 * 2 ^ R : ℝ) := by
      exact_mod_cast (ballFinset_card_lt R).le
    have hden_pos : (0 : ℝ) < ((ballFinset R).card : ℝ) :=
      Nat.cast_pos.mpr (ballFinset_card_pos R)
    rw [ballDensityRatio_eq_div, hnum_eq, hden_eq]
    calc ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) * ρ (R - 1 - j)
        = (∑ j ∈ Finset.range K, ∑ u ∈ sphereFinset (R - j), if u ∈ S then (1 : ℝ) else 0) /
            (3 * 2 ^ R : ℝ) := by
          rw [show (∑ j ∈ Finset.range K,
                ∑ u ∈ sphereFinset (R - j), if u ∈ S then (1 : ℝ) else 0) / (3 * 2 ^ R : ℝ) =
              (∑ j ∈ Finset.range K,
                ∑ u ∈ sphereFinset (R - j), if u ∈ S then (1 : ℝ) else 0) *
              (3 * 2 ^ R : ℝ)⁻¹ from div_eq_mul_inv _ _, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← div_eq_mul_inv]
          rw [Finset.mem_range] at hj
          have hsub1 : R - 1 - j + 1 = R - j := by omega
          have hpow : (2 : ℝ) ^ (R - 1 - j) * (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ R := by
            rw [← pow_add]; congr 1; omega
          dsimp only [ρ]
          rw [card_sphereFinset_succ (R - 1 - j), hsub1]
          have hsc : ((3 * 2 ^ (R - 1 - j) : ℕ) : ℝ) = 3 * (2 : ℝ) ^ (R - 1 - j) := by
            push_cast; rfl
          rw [hsc, one_div_pow]
          have hne1 : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ (R - 1 - j) ≠ 0 := by positivity
          have hne3 : (2 : ℝ) ^ R ≠ 0 := by positivity
          field_simp [hne1, hne2, hne3]
          rw [← hpow]
          ring
      _ ≤ (∑ u ∈ ballFinset R, if u ∈ S then (1 : ℝ) else 0) / (3 * 2 ^ R : ℝ) :=
          div_le_div_of_nonneg_right hsum_ge (by positivity)
      _ ≤ (∑ u ∈ ballFinset R, if u ∈ S then (1 : ℝ) else 0) / ((ballFinset R).card : ℝ) :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            hden_pos hden_lt
  -- Contradiction if limsup < 4/7.
  by_contra hlt
  push Not at hlt
  set M := vertexDensity infCubicTree S cubicRoot
  set c := (M + 4 / 7) / 2 with hc_def
  have hMc : M < c := by linarith
  have hc47 : c < 4 / 7 := by linarith
  have hev : ∀ᶠ R in atTop, ballDensityRatio infCubicTree S cubicRoot R < c :=
    eventually_lt_of_limsup_lt hMc (isBoundedUnder_ballDensityRatio _ _ _)
  rw [eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  -- Pick K so (1 - (1/2)^K) * (4/7) > c.
  have hgap : 0 < 4 / 7 - c := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 / 2 : ℝ) ^ K < (4 / 7 - c) := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hgap (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨K, hK⟩
  have hgeom_all : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hgeom := hgeom_all K
  have hmargin : 0 < (1 - (1 / 2 : ℝ) ^ K) * (4 / 7) - c := by nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ((1 - (1 / 2 : ℝ) ^ K) * (4 / 7) - c))
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have : (0 : ℝ) < 2 / ((1 - (1 / 2 : ℝ) ^ K) * (4 / 7) - c) := by positivity
    linarith
  -- Sum hball_ge over R = R₀ + K + k for k ∈ range N.
  have hupper : ∑ k ∈ Finset.range N,
      ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) * ρ (R₀ + K + k - 1 - j) ≤ (N : ℝ) * c := by
    calc ∑ k ∈ Finset.range N,
          ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) * ρ (R₀ + K + k - 1 - j)
        ≤ ∑ k ∈ Finset.range N, ballDensityRatio infCubicTree S cubicRoot (R₀ + K + k) :=
          Finset.sum_le_sum fun k _ ↦ hball_ge K (R₀ + K + k) (by omega)
      _ ≤ ∑ _k ∈ Finset.range N, c :=
          Finset.sum_le_sum fun k _ ↦ (hR₀ (R₀ + K + k) (by omega)).le
      _ = (N : ℝ) * c := by simp
  have hlower : (1 - (1 / 2 : ℝ) ^ K) * ((N : ℝ) * (4 / 7) - 2) ≤
      ∑ k ∈ Finset.range N,
        ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) * ρ (R₀ + K + k - 1 - j) := by
    rw [Finset.sum_comm]
    calc (1 - (1 / 2 : ℝ) ^ K) * ((N : ℝ) * (4 / 7) - 2)
        = ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) * ((N : ℝ) * (4 / 7) - 2) := by
          rw [← Finset.sum_mul, hgeom]
      _ ≤ ∑ j ∈ Finset.range K,
            (1 / 2 : ℝ) ^ (j + 1) * (∑ k ∈ Finset.range N, ρ (R₀ + K - 1 - j + k)) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hsum_ρ (R₀ + K - 1 - j) N) (by positivity)
      _ = ∑ j ∈ Finset.range K,
            ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) * ρ (R₀ + K + k - 1 - j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 2
          omega
  have h2lt : (2 : ℝ) < (N : ℝ) * ((1 - (1 / 2 : ℝ) ^ K) * (4 / 7) - c) := by
    rwa [div_lt_iff₀ hmargin] at hN
  have h1le : (1 - (1 / 2 : ℝ) ^ K) ≤ 1 := by
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
  nlinarith

/-- Lower bound for Theorem 12 (`paper.md:259`): at every basepoint `w` of $T_3$, every RED:IC `S`
has vertex density at least $\frac{4}{7}$. -/
theorem four_sevenths_le_vertexDensity_infCubicTree {S : Set CubicTreeVertex}
    (hS : IsRedundantIdentifyingCode infCubicTree S) (w : CubicTreeVertex) :
    (4 : ℝ) / 7 ≤ vertexDensity infCubicTree S w := by
  obtain ⟨e, he⟩ := exists_aut_to_root w
  rw [← iso_vertexDensity_eq e S w, he]
  exact four_sevenths_le_vertexDensity_infCubicTree_root
    ((iso_isRedundantIdentifyingCode_iff e S).mpr hS)

/-- Every RED:IC on $T_3$ has code density at least $\frac{4}{7}$. -/
theorem four_sevenths_le_codeDensity_infCubicTree {S : Set CubicTreeVertex}
    (hS : IsRedundantIdentifyingCode infCubicTree S) :
    (4 : ℝ) / 7 ≤ codeDensity infCubicTree S :=
  le_csInf ⟨vertexDensity infCubicTree S cubicRoot, cubicRoot, rfl⟩ (by
    rintro _ ⟨w, rfl⟩
    exact four_sevenths_le_vertexDensity_infCubicTree hS w)


end Papers.arxiv_2112_01685
