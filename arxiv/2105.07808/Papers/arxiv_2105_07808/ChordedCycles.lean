module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Ali, Raúl M. Falcón, Muhammad
   Khalid Mahmood, "Local fractional metric dimension of rotationally symmetric planar graphs
   arisen from planar chorded cycles", arXiv:2105.07808 (v1), https://arxiv.org/abs/2105.07808.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing
public import Mathlib.Combinatorics.SimpleGraph.Circulant

import Mathlib.Tactic.FinCases

/-!
# The 25 Planar Chorded Cycles of Order at Most Six

Formalizes `chordedCycle`, the $2$ quadrilateral ($Q_1, Q_2$), $6$ pentagonal ($P_1, \dots, P_6$),
and $17$ hexagonal ($H_1, \dots, H_{17}$) planar chorded cycles (``,
``), strict cycle containment, connectedness, non-crossing edge orderings,
outerplanarity, Wagner planarity, and coalescence boundary-edge adjacency lemmas from Shahbaz Ali,
Raúl M. Falcón, and Muhammad Khalid Mahmood, *"Local fractional metric dimension of rotationally
symmetric planar graphs arisen from planar chorded cycles"*, `arXiv:2105.07808v1`, in Lean with
standard Lean axioms.

## Main declarations

* **Generic chorded cycle**: `chordedCycle`, `chordedCycle_adj`, `cycleGraph_le_chordedCycle`,
  `connected_chordedCycle`, `chordedCycle_adj_one_two`, `chordedCycle_adj_sub_two_sub_one`,
  `chordedCycle_adj_sub_one_sub_two`.
* **Quadrilateral chorded cycles ($Q_1, Q_2$)**: `quadChordedCycle1`, `quadChordedCycle2`,
  `quadChords`, `quadChordedCycle`.
* **Pentagonal chorded cycles ($P_1, \dots, P_6$)**: `pentChordedCycle1`--`pentChordedCycle6`,
  `pentChords`, `pentChordedCycle`.
* **Hexagonal chorded cycles ($H_1, \dots, H_{17}$)**: `hexChordedCycle1`--`hexChordedCycle17`,
  `hexChords`, `hexChordedCycle`.
* **Planarity & connectivity**: `cycleGraph_lt_quadChordedCycle`, `cycleGraph_lt_pentChordedCycle`,
  `cycleGraph_lt_hexChordedCycle`, `connected_quadChordedCycle`, `connected_pentChordedCycle`,
  `connected_hexChordedCycle`, `isOuterplanar_quadChordedCycle`, `isOuterplanar_pentChordedCycle`,
  `isOuterplanar_hexChordedCycle`, `isWagnerPlanar_quadChordedCycle`,
  `isWagnerPlanar_pentChordedCycle`, `isWagnerPlanar_hexChordedCycle`.

## Source correspondence

* `` (`main.tex` lines 79--86) and `` (`main.tex` lines
  168--178): the $25$ labeled planar chorded cycles of orders $4, 5, 6$.
* `` (`main.tex` lines 152--164): boundary edges $v_2 v_3$ (`(1, 2)`) and
  $v_{n-1} v_n$ (`(n - 2, n - 1)`) present in every `chordedCycle n chords` with `4 ≤ n`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07808

section PlanarChordedCycles

/-- Chorded cycle on `Fin n` obtained by adjoining undirected chords from `chords` to
`SimpleGraph.cycleGraph n`. -/
@[expose] def chordedCycle (n : ℕ) (chords : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.cycleGraph n ⊔ SimpleGraph.fromRel fun u v ↦ (u, v) ∈ chords ∨ (v, u) ∈ chords

lemma chordedCycle_def (n : ℕ) (chords : List (Fin n × Fin n)) :
    chordedCycle n chords = (SimpleGraph.cycleGraph n ⊔
      SimpleGraph.fromRel fun u v ↦ (u, v) ∈ chords ∨ (v, u) ∈ chords) := by rfl

@[simp, grind =]
lemma chordedCycle_adj {n : ℕ} {chords : List (Fin n × Fin n)} (u v : Fin n) :
    (chordedCycle n chords).Adj u v ↔
      (SimpleGraph.cycleGraph n).Adj u v ∨ (u ≠ v ∧ ((u, v) ∈ chords ∨ (v, u) ∈ chords)) := by
  rw [chordedCycle_def, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
  exact or_congr_right (and_congr_right fun _ ↦ by tauto)

instance instDecidableRelChordedCycleAdj (n : ℕ) (chords : List (Fin n × Fin n)) :
    DecidableRel (chordedCycle n chords).Adj :=
  fun u v ↦ decidable_of_iff' _ (chordedCycle_adj u v)

lemma cycleGraph_le_chordedCycle (n : ℕ) (chords : List (Fin n × Fin n)) :
    SimpleGraph.cycleGraph n ≤ chordedCycle n chords := le_sup_left

/-- Every `chordedCycle (n + 1) chords` is connected. -/
theorem connected_chordedCycle (n : ℕ) (chords : List (Fin (n + 1) × Fin (n + 1))) :
    (chordedCycle (n + 1) chords).Connected :=
  SimpleGraph.connected_cycleGraph_add_one.mono (cycleGraph_le_chordedCycle _ _)

/-- In every `chordedCycle n chords` with `4 ≤ n`, vertices `1` and `2` ($v_2$ and $v_3$) are
adjacent. -/
theorem chordedCycle_adj_one_two {n : ℕ} (hn : 4 ≤ n) (chords : List (Fin n × Fin n)) :
    (chordedCycle n chords).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := by
  apply cycleGraph_le_chordedCycle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [SimpleGraph.cycleGraph_adj']
  exact Or.inr (by rw [Fin.sub_val_of_le (Fin.mk_le_mk.mpr (by omega))]; rfl)

/-- In every `chordedCycle n chords` with `4 ≤ n`, vertices `n - 2` and `n - 1` ($v_{n-1}$ and
$v_n$) are adjacent. -/
theorem chordedCycle_adj_sub_two_sub_one {n : ℕ} (hn : 4 ≤ n) (chords : List (Fin n × Fin n)) :
    (chordedCycle n chords).Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ := by
  apply cycleGraph_le_chordedCycle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [SimpleGraph.cycleGraph_adj']
  exact Or.inr (by rw [Fin.sub_val_of_le (Fin.mk_le_mk.mpr (by omega))]; dsimp; omega)

/-- In every `chordedCycle n chords` with `4 ≤ n`, vertices `n - 1` and `n - 2` ($v_n$ and
$v_{n-1}$) are adjacent. -/
theorem chordedCycle_adj_sub_one_sub_two {n : ℕ} (hn : 4 ≤ n) (chords : List (Fin n × Fin n)) :
    (chordedCycle n chords).Adj ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ :=
  (chordedCycle_adj_sub_two_sub_one hn chords).symm

private lemma not_cycleGraph_adj_of_chord_gap {n : ℕ} {u v : Fin n}
    (hgap : u.val + 2 ≤ v.val) (hnot_wrap : ¬ (u.val = 0 ∧ v.val = n - 1)) :
    ¬ (SimpleGraph.cycleGraph n).Adj u v := by
  have hv := v.isLt
  match n with
  | 0 | 1 | 2 | 3 => omega
  | k + 4 =>
    rw [SimpleGraph.cycleGraph_adj']
    have h1 : (v - u).val = v.val - u.val := Fin.sub_val_of_le (Fin.le_def.mpr (by omega))
    have hlt : u < v := Fin.lt_def.mpr (by omega)
    have h2 : (u - v).val = k + 4 + u.val - v.val := (@Fin.coe_sub_iff_lt (k + 4) u v).mpr hlt
    omega

private def isPlanarChordList (n : ℕ) (chords : List (Fin n × Fin n)) : Bool :=
  !chords.isEmpty &&
  chords.all (fun p ↦ decide (p.1.val + 2 ≤ p.2.val ∧ ¬ (p.1.val = 0 ∧ p.2.val = n - 1))) &&
  chords.all (fun p ↦ chords.all (fun q ↦ !decide (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)))

private lemma cycleGraph_lt_of_isPlanarChordList {n : ℕ} {chords : List (Fin n × Fin n)}
    (h : isPlanarChordList n chords = true) :
    SimpleGraph.cycleGraph n < chordedCycle n chords := by
  simp only [isPlanarChordList, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨u, v⟩, hmem⟩ := List.exists_mem_of_ne_nil chords h.1.1
  obtain ⟨hg, hnw⟩ := h.1.2 (u, v) hmem
  dsimp at hg hnw
  refine lt_of_le_of_ne (cycleGraph_le_chordedCycle n chords) fun heq ↦
    not_cycleGraph_adj_of_chord_gap hg hnw (heq ▸ (chordedCycle_adj u v).mpr
      (Or.inr ⟨fun huv ↦ by subst huv; omega, Or.inl hmem⟩))

private lemma hasNoncrossingEdges_of_isPlanarChordList {n : ℕ} {chords : List (Fin n × Fin n)}
    (h : isPlanarChordList n chords = true) :
    (chordedCycle n chords).HasNoncrossingEdges := by
  simp only [isPlanarChordList, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  rw [SimpleGraph.hasNoncrossingEdges_iff]
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  rw [Fin.lt_def] at hij hjk hkl; have hl := l.isLt
  have hnik := not_cycleGraph_adj_of_chord_gap (u := i) (v := k) (by omega) (by omega)
  have hnjl := not_cycleGraph_adj_of_chord_gap (u := j) (v := l) (by omega) (by omega)
  rw [chordedCycle_adj] at hik hjl
  have hik' : (i, k) ∈ chords :=
    (hik.resolve_left hnik).2.elim id fun hm ↦ by have hg := (h.1.2 (k, i) hm).1; dsimp at hg; omega
  have hjl' : (j, l) ∈ chords :=
    (hjl.resolve_left hnjl).2.elim id fun hm ↦ by have hg := (h.1.2 (l, j) hm).1; dsimp at hg; omega
  exact h.2 (i, k) hik' (j, l) hjl' ⟨Fin.lt_def.mpr hij, Fin.lt_def.mpr hjk, Fin.lt_def.mpr hkl⟩

/-- Quadrilateral planar chorded cycle $Q_1$ with chord $\{v_1, v_3\}$. -/
@[expose] def quadChordedCycle1 : SimpleGraph (Fin 4) := chordedCycle 4 [(0, 2)]
/-- Quadrilateral planar chorded cycle $Q_2$ with chord $\{v_2, v_4\}$. -/
@[expose] def quadChordedCycle2 : SimpleGraph (Fin 4) := chordedCycle 4 [(1, 3)]

/-- Chord list for the $i$-th quadrilateral planar chorded cycle. -/
@[expose] def quadChords (i : Fin 2) : List (Fin 4 × Fin 4) :=
  match i.val with | 0 => [(0, 2)] | _ => [(1, 3)]

/-- Indexed family of the $2$ quadrilateral planar chorded cycles $Q_1, Q_2$. -/
@[expose] def quadChordedCycle (i : Fin 2) : SimpleGraph (Fin 4) := chordedCycle 4 (quadChords i)
@[simp] lemma quadChordedCycle_zero : quadChordedCycle 0 = quadChordedCycle1 := by rfl
@[simp] lemma quadChordedCycle_one : quadChordedCycle 1 = quadChordedCycle2 := by rfl

/-- Pentagonal planar chorded cycle $P_1$ with chord $\{v_1, v_3\}$. -/
@[expose] def pentChordedCycle1 : SimpleGraph (Fin 5) := chordedCycle 5 [(0, 2)]
/-- Pentagonal planar chorded cycle $P_2$ with chord $\{v_2, v_5\}$. -/
@[expose] def pentChordedCycle2 : SimpleGraph (Fin 5) := chordedCycle 5 [(1, 4)]
/-- Pentagonal planar chorded cycle $P_3$ with chord $\{v_2, v_4\}$. -/
@[expose] def pentChordedCycle3 : SimpleGraph (Fin 5) := chordedCycle 5 [(1, 3)]
/-- Pentagonal planar chorded cycle $P_4$ with chords $\{v_1, v_3\}, \{v_1, v_4\}$. -/
@[expose] def pentChordedCycle4 : SimpleGraph (Fin 5) := chordedCycle 5 [(0, 2), (0, 3)]
/-- Pentagonal planar chorded cycle $P_5$ with chords $\{v_1, v_4\}, \{v_2, v_4\}$. -/
@[expose] def pentChordedCycle5 : SimpleGraph (Fin 5) := chordedCycle 5 [(0, 3), (1, 3)]
/-- Pentagonal planar chorded cycle $P_6$ with chords $\{v_2, v_4\}, \{v_2, v_5\}$. -/
@[expose] def pentChordedCycle6 : SimpleGraph (Fin 5) := chordedCycle 5 [(1, 3), (1, 4)]

/-- Chord list for the $i$-th pentagonal planar chorded cycle. -/
@[expose] def pentChords (i : Fin 6) : List (Fin 5 × Fin 5) :=
  match i.val with
  | 0 => [(0, 2)] | 1 => [(1, 4)] | 2 => [(1, 3)]
  | 3 => [(0, 2), (0, 3)] | 4 => [(0, 3), (1, 3)] | _ => [(1, 3), (1, 4)]

/-- Indexed family of the $6$ pentagonal planar chorded cycles $P_1, \dots, P_6$. -/
@[expose] def pentChordedCycle (i : Fin 6) : SimpleGraph (Fin 5) := chordedCycle 5 (pentChords i)
@[simp] lemma pentChordedCycle_zero : pentChordedCycle 0 = pentChordedCycle1 := by rfl
@[simp] lemma pentChordedCycle_one : pentChordedCycle 1 = pentChordedCycle2 := by rfl
@[simp] lemma pentChordedCycle_two : pentChordedCycle 2 = pentChordedCycle3 := by rfl
@[simp] lemma pentChordedCycle_three : pentChordedCycle 3 = pentChordedCycle4 := by rfl
@[simp] lemma pentChordedCycle_four : pentChordedCycle 4 = pentChordedCycle5 := by rfl
@[simp] lemma pentChordedCycle_five : pentChordedCycle 5 = pentChordedCycle6 := by rfl

/-- Hexagonal planar chorded cycle $H_1$ with chord $\{v_1, v_4\}$. -/
@[expose] def hexChordedCycle1 : SimpleGraph (Fin 6) := chordedCycle 6 [(0, 3)]
/-- Hexagonal planar chorded cycle $H_2$ with chord $\{v_3, v_6\}$. -/
@[expose] def hexChordedCycle2 : SimpleGraph (Fin 6) := chordedCycle 6 [(2, 5)]
/-- Hexagonal planar chorded cycle $H_3$ with chord $\{v_1, v_5\}$. -/
@[expose] def hexChordedCycle3 : SimpleGraph (Fin 6) := chordedCycle 6 [(0, 4)]
/-- Hexagonal planar chorded cycle $H_4$ with chord $\{v_3, v_5\}$. -/
@[expose] def hexChordedCycle4 : SimpleGraph (Fin 6) := chordedCycle 6 [(2, 4)]
/-- Hexagonal planar chorded cycle $H_5$ with chords $\{v_1, v_4\}, \{v_1, v_5\}$. -/
@[expose] def hexChordedCycle5 : SimpleGraph (Fin 6) := chordedCycle 6 [(0, 3), (0, 4)]
/-- Hexagonal planar chorded cycle $H_6$ with chords $\{v_3, v_6\}, \{v_4, v_6\}$. -/
@[expose] def hexChordedCycle6 : SimpleGraph (Fin 6) := chordedCycle 6 [(2, 5), (3, 5)]
/-- Hexagonal planar chorded cycle $H_7$ with chords $\{v_2, v_6\}, \{v_3, v_6\}$. -/
@[expose] def hexChordedCycle7 : SimpleGraph (Fin 6) := chordedCycle 6 [(1, 5), (2, 5)]
/-- Hexagonal planar chorded cycle $H_8$ with chords $\{v_2, v_6\}, \{v_4, v_6\}$. -/
@[expose] def hexChordedCycle8 : SimpleGraph (Fin 6) := chordedCycle 6 [(1, 5), (3, 5)]
/-- Hexagonal planar chorded cycle $H_9$ with chords $\{v_1, v_3\}, \{v_1, v_5\}$. -/
@[expose] def hexChordedCycle9 : SimpleGraph (Fin 6) := chordedCycle 6 [(0, 2), (0, 4)]
/-- Hexagonal planar chorded cycle $H_{10}$ with chords $\{v_2, v_6\}, \{v_3, v_5\}$. -/
@[expose] def hexChordedCycle10 : SimpleGraph (Fin 6) := chordedCycle 6 [(1, 5), (2, 4)]
/-- Hexagonal planar chorded cycle $H_{11}$ with chords $\{v_1, v_3\}, \{v_4, v_6\}$. -/
@[expose] def hexChordedCycle11 : SimpleGraph (Fin 6) := chordedCycle 6 [(0, 2), (3, 5)]
/-- Hexagonal chorded cycle $H_{12}$ with chords $\{v_1, v_3\}, \{v_1, v_5\}, \{v_3, v_5\}$. -/
@[expose] def hexChordedCycle12 : SimpleGraph (Fin 6) := chordedCycle 6 [(0, 2), (0, 4), (2, 4)]
/-- Hexagonal chorded cycle $H_{13}$ with chords $\{v_1, v_3\}, \{v_1, v_4\}, \{v_4, v_6\}$. -/
@[expose] def hexChordedCycle13 : SimpleGraph (Fin 6) := chordedCycle 6 [(0, 2), (0, 3), (3, 5)]
/-- Hexagonal chorded cycle $H_{14}$ with chords $\{v_1, v_3\}, \{v_3, v_6\}, \{v_4, v_6\}$. -/
@[expose] def hexChordedCycle14 : SimpleGraph (Fin 6) := chordedCycle 6 [(0, 2), (2, 5), (3, 5)]
/-- Hexagonal chorded cycle $H_{15}$ with chords $\{v_2, v_6\}, \{v_3, v_5\}, \{v_3, v_6\}$. -/
@[expose] def hexChordedCycle15 : SimpleGraph (Fin 6) := chordedCycle 6 [(1, 5), (2, 4), (2, 5)]
/-- Hexagonal chorded cycle $H_{16}$ with chords $\{v_1, v_3\}, \{v_1, v_4\}, \{v_1, v_5\}$. -/
@[expose] def hexChordedCycle16 : SimpleGraph (Fin 6) := chordedCycle 6 [(0, 2), (0, 3), (0, 4)]
/-- Hexagonal chorded cycle $H_{17}$ with chords $\{v_2, v_4\}, \{v_2, v_5\}, \{v_2, v_6\}$. -/
@[expose] def hexChordedCycle17 : SimpleGraph (Fin 6) := chordedCycle 6 [(1, 3), (1, 4), (1, 5)]

/-- Chord list for the $i$-th hexagonal planar chorded cycle. -/
@[expose] def hexChords (i : Fin 17) : List (Fin 6 × Fin 6) :=
  match i.val with
  | 0 => [(0, 3)] | 1 => [(2, 5)] | 2 => [(0, 4)] | 3 => [(2, 4)]
  | 4 => [(0, 3), (0, 4)] | 5 => [(2, 5), (3, 5)] | 6 => [(1, 5), (2, 5)]
  | 7 => [(1, 5), (3, 5)] | 8 => [(0, 2), (0, 4)] | 9 => [(1, 5), (2, 4)]
  | 10 => [(0, 2), (3, 5)] | 11 => [(0, 2), (0, 4), (2, 4)]
  | 12 => [(0, 2), (0, 3), (3, 5)] | 13 => [(0, 2), (2, 5), (3, 5)]
  | 14 => [(1, 5), (2, 4), (2, 5)] | 15 => [(0, 2), (0, 3), (0, 4)]
  | _ => [(1, 3), (1, 4), (1, 5)]

/-- Indexed family of the $17$ hexagonal planar chorded cycles $H_1, \dots, H_{17}$. -/
@[expose] def hexChordedCycle (i : Fin 17) : SimpleGraph (Fin 6) := chordedCycle 6 (hexChords i)
@[simp] lemma hexChordedCycle_zero : hexChordedCycle 0 = hexChordedCycle1 := by rfl
@[simp] lemma hexChordedCycle_one : hexChordedCycle 1 = hexChordedCycle2 := by rfl
@[simp] lemma hexChordedCycle_two : hexChordedCycle 2 = hexChordedCycle3 := by rfl
@[simp] lemma hexChordedCycle_three : hexChordedCycle 3 = hexChordedCycle4 := by rfl
@[simp] lemma hexChordedCycle_four : hexChordedCycle 4 = hexChordedCycle5 := by rfl
@[simp] lemma hexChordedCycle_five : hexChordedCycle 5 = hexChordedCycle6 := by rfl
@[simp] lemma hexChordedCycle_six : hexChordedCycle 6 = hexChordedCycle7 := by rfl
@[simp] lemma hexChordedCycle_seven : hexChordedCycle 7 = hexChordedCycle8 := by rfl
@[simp] lemma hexChordedCycle_eight : hexChordedCycle 8 = hexChordedCycle9 := by rfl
@[simp] lemma hexChordedCycle_nine : hexChordedCycle 9 = hexChordedCycle10 := by rfl
@[simp] lemma hexChordedCycle_ten : hexChordedCycle 10 = hexChordedCycle11 := by rfl
@[simp] lemma hexChordedCycle_eleven : hexChordedCycle 11 = hexChordedCycle12 := by rfl
@[simp] lemma hexChordedCycle_twelve : hexChordedCycle 12 = hexChordedCycle13 := by rfl
@[simp] lemma hexChordedCycle_thirteen : hexChordedCycle 13 = hexChordedCycle14 := by rfl
@[simp] lemma hexChordedCycle_fourteen : hexChordedCycle 14 = hexChordedCycle15 := by rfl
@[simp] lemma hexChordedCycle_fifteen : hexChordedCycle 15 = hexChordedCycle16 := by rfl
@[simp] lemma hexChordedCycle_sixteen : hexChordedCycle 16 = hexChordedCycle17 := by rfl

instance instDecidableRelQuadChordedCycleAdj (i : Fin 2) :
    DecidableRel (quadChordedCycle i).Adj := fun u v ↦
  decidable_of_iff' ((chordedCycle 4 (quadChords i)).Adj u v) Iff.rfl
instance instDecidableRelPentChordedCycleAdj (i : Fin 6) :
    DecidableRel (pentChordedCycle i).Adj := fun u v ↦
  decidable_of_iff' ((chordedCycle 5 (pentChords i)).Adj u v) Iff.rfl
instance instDecidableRelHexChordedCycleAdj (i : Fin 17) :
    DecidableRel (hexChordedCycle i).Adj := fun u v ↦
  decidable_of_iff' ((chordedCycle 6 (hexChords i)).Adj u v) Iff.rfl

private lemma isPlanarChordList_quadChords : ∀ i : Fin 2, isPlanarChordList 4 (quadChords i) := by
  decide
private lemma isPlanarChordList_pentChords : ∀ i : Fin 6, isPlanarChordList 5 (pentChords i) := by
  decide
private lemma isPlanarChordList_hexChords : ∀ i : Fin 17, isPlanarChordList 6 (hexChords i) := by
  decide

/-- Every quadrilateral chorded cycle strictly contains `SimpleGraph.cycleGraph 4`. -/
theorem cycleGraph_lt_quadChordedCycle (i : Fin 2) :
    SimpleGraph.cycleGraph 4 < quadChordedCycle i :=
  cycleGraph_lt_of_isPlanarChordList (isPlanarChordList_quadChords i)

/-- Every pentagonal chorded cycle strictly contains `SimpleGraph.cycleGraph 5`. -/
theorem cycleGraph_lt_pentChordedCycle (i : Fin 6) :
    SimpleGraph.cycleGraph 5 < pentChordedCycle i :=
  cycleGraph_lt_of_isPlanarChordList (isPlanarChordList_pentChords i)

/-- Every hexagonal chorded cycle strictly contains `SimpleGraph.cycleGraph 6`. -/
theorem cycleGraph_lt_hexChordedCycle (i : Fin 17) :
    SimpleGraph.cycleGraph 6 < hexChordedCycle i :=
  cycleGraph_lt_of_isPlanarChordList (isPlanarChordList_hexChords i)

/-- Every quadrilateral chorded cycle is connected. -/
theorem connected_quadChordedCycle (i : Fin 2) : (quadChordedCycle i).Connected :=
  connected_chordedCycle 3 (quadChords i)

/-- Every pentagonal chorded cycle is connected. -/
theorem connected_pentChordedCycle (i : Fin 6) : (pentChordedCycle i).Connected :=
  connected_chordedCycle 4 (pentChords i)

/-- Every hexagonal chorded cycle is connected. -/
theorem connected_hexChordedCycle (i : Fin 17) : (hexChordedCycle i).Connected :=
  connected_chordedCycle 5 (hexChords i)

/-- Every quadrilateral chorded cycle has pairwise non-crossing edges on `Fin 4`. -/
theorem hasNoncrossingEdges_quadChordedCycle (i : Fin 2) :
    (quadChordedCycle i).HasNoncrossingEdges :=
  hasNoncrossingEdges_of_isPlanarChordList (isPlanarChordList_quadChords i)

/-- Every pentagonal chorded cycle has pairwise non-crossing edges on `Fin 5`. -/
theorem hasNoncrossingEdges_pentChordedCycle (i : Fin 6) :
    (pentChordedCycle i).HasNoncrossingEdges :=
  hasNoncrossingEdges_of_isPlanarChordList (isPlanarChordList_pentChords i)

/-- Every hexagonal chorded cycle has pairwise non-crossing edges on `Fin 6`. -/
theorem hasNoncrossingEdges_hexChordedCycle (i : Fin 17) :
    (hexChordedCycle i).HasNoncrossingEdges :=
  hasNoncrossingEdges_of_isPlanarChordList (isPlanarChordList_hexChords i)

/-- Every quadrilateral chorded cycle is outerplanar. -/
theorem isOuterplanar_quadChordedCycle (i : Fin 2) : (quadChordedCycle i).IsOuterplanar :=
  (hasNoncrossingEdges_quadChordedCycle i).isOuterplanar

/-- Every pentagonal chorded cycle is outerplanar. -/
theorem isOuterplanar_pentChordedCycle (i : Fin 6) : (pentChordedCycle i).IsOuterplanar :=
  (hasNoncrossingEdges_pentChordedCycle i).isOuterplanar

/-- Every hexagonal chorded cycle is outerplanar. -/
theorem isOuterplanar_hexChordedCycle (i : Fin 17) : (hexChordedCycle i).IsOuterplanar :=
  (hasNoncrossingEdges_hexChordedCycle i).isOuterplanar

/-- Every quadrilateral chorded cycle is Wagner planar (with Wagner-planar universal-apex join). -/
theorem isWagnerPlanar_quadChordedCycle (i : Fin 2) :
    (quadChordedCycle i).IsWagnerPlanar ∧
      ((quadChordedCycle i).join (⊥ : SimpleGraph Unit)).IsWagnerPlanar :=
  ⟨(isOuterplanar_quadChordedCycle i).isWagnerPlanar,
    (SimpleGraph.isOuterplanar_iff_isWagnerPlanar_join_bot _).mp (isOuterplanar_quadChordedCycle i)⟩

/-- Every pentagonal chorded cycle is Wagner planar (with Wagner-planar universal-apex join). -/
theorem isWagnerPlanar_pentChordedCycle (i : Fin 6) :
    (pentChordedCycle i).IsWagnerPlanar ∧
      ((pentChordedCycle i).join (⊥ : SimpleGraph Unit)).IsWagnerPlanar :=
  ⟨(isOuterplanar_pentChordedCycle i).isWagnerPlanar,
    (SimpleGraph.isOuterplanar_iff_isWagnerPlanar_join_bot _).mp (isOuterplanar_pentChordedCycle i)⟩

/-- Every hexagonal chorded cycle is Wagner planar (with Wagner-planar universal-apex join). -/
theorem isWagnerPlanar_hexChordedCycle (i : Fin 17) :
    (hexChordedCycle i).IsWagnerPlanar ∧
      ((hexChordedCycle i).join (⊥ : SimpleGraph Unit)).IsWagnerPlanar :=
  ⟨(isOuterplanar_hexChordedCycle i).isWagnerPlanar,
    (SimpleGraph.isOuterplanar_iff_isWagnerPlanar_join_bot _).mp (isOuterplanar_hexChordedCycle i)⟩

end PlanarChordedCycles

end Papers.arxiv_2105_07808
