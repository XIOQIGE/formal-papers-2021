module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.Separators

import Mathlib.Data.Finset.Card

/-!
# Canonical Left/Middle/Right Ribbon and Shape Decomposition

Canonical decomposition `R = L ∘ T ∘ Rᵀ` of proper ribbons and shapes (`lem:shape-decomposition`,
`norm-bounds-and-factoring.tex:220-270`) and middle-part connectivity
(`prop:middle-shape-connectivity`) for `arXiv:2111.09250`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph

/-! ### Exact canonical decomposition of proper ribbons (`lem:shape-decomposition`) -/

namespace Ribbon

/-- A ribbon `R` is a left ribbon iff it is proper, `R.B` is the unique MVS between `R.A` and
`R.B` in `R.simpleGraph` restricted to `R.V`, there are no edges inside `R.B`, and every vertex in
`R.V \ R.B` is reachable from `R.A` without passing through `R.B`. -/
@[expose]
def IsLeft {n : ℕ} (R : Ribbon n) : Prop :=
  R.IsProper ∧
  (∀ S : Finset (Fin n), S ⊆ R.V → (IsMinVertexSep R.simpleGraph R.A R.B S ↔ S = R.B)) ∧
  (∀ e ∈ R.E, ¬ ∀ x ∈ e.1, x ∈ R.B) ∧
  (∀ x ∈ R.V, x ∉ R.B → x ∈ reachableAvoiding R.simpleGraph R.A R.B)

/-- Characterization of `Ribbon.IsLeft`. -/
theorem isLeft_iff {n : ℕ} (R : Ribbon n) : R.IsLeft ↔ R.IsProper ∧
    (∀ S : Finset (Fin n), S ⊆ R.V → (IsMinVertexSep R.simpleGraph R.A R.B S ↔ S = R.B)) ∧
    (∀ e ∈ R.E, ¬ ∀ x ∈ e.1, x ∈ R.B) ∧
    (∀ x ∈ R.V, x ∉ R.B → x ∈ reachableAvoiding R.simpleGraph R.A R.B) := Iff.rfl

/-- A ribbon `T` is a middle ribbon iff `T.A` is the LMVS and `T.B` is the RMVS of `T`. -/
@[expose]
def IsMiddle {n : ℕ} (T : Ribbon n) : Prop :=
  IsLeftmostMVS T.simpleGraph T.A T.B T.A ∧ IsRightmostMVS T.simpleGraph T.A T.B T.B

/-- Characterization of `Ribbon.IsMiddle`. -/
theorem isMiddle_iff {n : ℕ} (T : Ribbon n) : T.IsMiddle ↔
    IsLeftmostMVS T.simpleGraph T.A T.B T.A ∧ IsRightmostMVS T.simpleGraph T.A T.B T.B := Iff.rfl

/-- A ribbon `R` is a right ribbon iff `R.transpose` is a left ribbon. -/
@[expose]
def IsRight {n : ℕ} (R : Ribbon n) : Prop :=
  R.transpose.IsLeft

/-- Two composable ribbons `R, S` (`R.B = S.A`) are properly composable iff they share no vertices
beyond `R.B = S.A` (`psdness.tex:391-394`). -/
@[expose]
def ProperlyComposable {n : ℕ} (R S : Ribbon n) : Prop :=
  R.B = S.A ∧ R.V ∩ S.V = R.B

/-- Helper: every vertex on a walk of `R.simpleGraph` starting inside `R.V` stays inside `R.V`,
and every non-trivial walk starts and ends in `R.V`. -/
theorem walk_mem_V {n : ℕ} (R : Ribbon n) {a b : Fin n} (ha : a ∈ R.V)
    (w : R.simpleGraph.Walk a b) : ∀ x ∈ w.support, x ∈ R.V := by
  induction w with
  | @nil u => intro x hx; simpa [show x = u by simpa using hx] using ha
  | @cons a b c hab w' ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · have hb : b ∈ R.V := R.hE _ (Ribbon.simpleGraph_adj.mp hab).2 b (Sym2.mem_mk_right a b)
      exact ih hb x hx

/-- Helper: any MVS of `R.simpleGraph` between `R.A` and `R.B` is a subset of `R.V`. -/
theorem mvs_subset_V {n : ℕ} (R : Ribbon n) {S : Finset (Fin n)}
    (hS : IsMinVertexSep R.simpleGraph R.A R.B S) : S ⊆ R.V := by
  have hsub : S ∩ R.V ⊆ S := Finset.inter_subset_left
  have hsep : IsVertexSep R.simpleGraph R.A R.B (S ∩ R.V) := by
    intro a ha b hb w
    obtain ⟨x, hx, hxS⟩ := hS.1 a ha b hb w
    exact ⟨x, hx, Finset.mem_inter.mpr ⟨hxS, walk_mem_V R (R.hA ha) w x hx⟩⟩
  have hge := mvsCard_le_card hsep
  have hEq : S ∩ R.V = S := Finset.eq_of_subset_of_card_le hsub (by rw [hS.2]; exact hge)
  intro x hx; rw [← hEq] at hx; exact (Finset.mem_inter.mp hx).2

/-- Leftmost MVS of a ribbon `R`. -/
@[expose] noncomputable def lmvs {n : ℕ} (R : Ribbon n) : Finset (Fin n) :=
  Papers.arxiv_2111_09250.lmvs R.simpleGraph R.A R.B

/-- Formula for `Ribbon.lmvs`. -/
theorem lmvs_eq {n : ℕ} (R : Ribbon n) :
    R.lmvs = Papers.arxiv_2111_09250.lmvs R.simpleGraph R.A R.B := rfl

/-- Rightmost MVS of a ribbon `R`. -/
@[expose] noncomputable def rmvs {n : ℕ} (R : Ribbon n) : Finset (Fin n) :=
  Papers.arxiv_2111_09250.rmvs R.simpleGraph R.A R.B

/-- Formula for `Ribbon.rmvs`. -/
theorem rmvs_eq {n : ℕ} (R : Ribbon n) :
    R.rmvs = Papers.arxiv_2111_09250.rmvs R.simpleGraph R.A R.B := rfl

/-- `R.lmvs ⊆ R.V` and `R.rmvs ⊆ R.V`. -/
theorem lmvs_subset_V {n : ℕ} (R : Ribbon n) : R.lmvs ⊆ R.V :=
  mvs_subset_V R (isLeftmostMVS_lmvs R.simpleGraph R.A R.B).1

theorem rmvs_subset_V {n : ℕ} (R : Ribbon n) : R.rmvs ⊆ R.V := by
  have h := (isRightmostMVS_rmvs R.simpleGraph R.A R.B).1
  have h' : IsMinVertexSep R.simpleGraph R.A R.B R.rmvs :=
    ⟨isVertexSep_comm.mp h.1, by rw [mvsCard_comm]; exact h.2⟩
  exact mvs_subset_V R h'

/-- Transposing a ribbon preserves its underlying simple graph. -/
@[simp]
theorem transpose_simpleGraph {n : ℕ} (R : Ribbon n) : R.transpose.simpleGraph = R.simpleGraph := by
  ext a b
  simp [Ribbon.simpleGraph_adj]

/-- The LMVS of `R.transpose` equals the RMVS of `R`. -/
@[simp]
theorem transpose_lmvs {n : ℕ} (R : Ribbon n) : R.transpose.lmvs = R.rmvs := by
  simp only [Ribbon.lmvs, Ribbon.rmvs, Ribbon.transpose_simpleGraph, rmvs_eq_lmvs]
  rfl

/-- Vertices of the canonical left part of `R`:
`reachableAvoiding R.simpleGraph R.A R.lmvs ∪ R.lmvs`. -/
@[expose] noncomputable def leftVerts {n : ℕ} (R : Ribbon n) : Finset (Fin n) :=
  reachableAvoiding R.simpleGraph R.A R.lmvs ∪ R.lmvs

/-- Formula for `Ribbon.leftVerts`. -/
theorem leftVerts_eq {n : ℕ} (R : Ribbon n) :
    R.leftVerts = reachableAvoiding R.simpleGraph R.A R.lmvs ∪ R.lmvs := rfl

/-- Vertices of the canonical right part of `R`:
`reachableAvoiding R.simpleGraph R.B R.rmvs ∪ R.rmvs`. -/
@[expose] noncomputable def rightVerts {n : ℕ} (R : Ribbon n) : Finset (Fin n) :=
  reachableAvoiding R.simpleGraph R.B R.rmvs ∪ R.rmvs

/-- Vertices of the canonical middle part of `R`. -/
@[expose] noncomputable def middleVerts {n : ℕ} (R : Ribbon n) : Finset (Fin n) :=
  (R.V \ (reachableAvoiding R.simpleGraph R.A R.lmvs ∪
      reachableAvoiding R.simpleGraph R.B R.rmvs)) ∪
    R.lmvs ∪ R.rmvs

/-- `reachableAvoiding R.simpleGraph R.A R.lmvs` is disjoint from `R.rmvs`, and
`reachableAvoiding R.simpleGraph R.A R.lmvs` is disjoint from
`reachableAvoiding R.simpleGraph R.B R.rmvs`. -/
theorem disjoint_leftReach_rightReach {n : ℕ} (R : Ribbon n) :
    Disjoint (reachableAvoiding R.simpleGraph R.A R.lmvs)
      (reachableAvoiding R.simpleGraph R.B R.rmvs) := by
  rw [Finset.disjoint_left]
  intro v hvL hvR
  obtain ⟨a, ha, w₁, hw₁⟩ := mem_reachableAvoiding.mp hvL
  obtain ⟨b, hb, w₂, hw₂⟩ := mem_reachableAvoiding.mp hvR
  have hLsep := (isLeftmostMVS_lmvs R.simpleGraph R.A R.B).1.1
  obtain ⟨x, hx, hxL⟩ := hLsep a ha b hb (w₁.append w₂.reverse)
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
  rcases hx with hx1 | hx2
  · exact hw₁ x hx1 hxL
  · have hx2' : x ∈ w₂.support := by
      simpa [SimpleGraph.Walk.support_reverse] using List.mem_of_mem_tail hx2
    have hLmvs := (isLeftmostMVS_lmvs R.simpleGraph R.A R.B).1
    have hLmvs_comm : IsMinVertexSep R.simpleGraph R.B R.A R.lmvs :=
      ⟨isVertexSep_comm.mp hLmvs.1, by rw [mvsCard_comm]; exact hLmvs.2⟩
    obtain ⟨y, hy, hyR⟩ := (isRightmostMVS_rmvs R.simpleGraph R.A R.B).2 R.lmvs hLmvs_comm
      b hb x hxL (w₂.takeUntil x hx2')
    exact hw₂ y (SimpleGraph.Walk.support_takeUntil_subset_support w₂ hx2' hy) hyR

/-- Every edge of `R` lies in at least one of the three regions:
(1) left (`e ⊆ leftVerts`, not inside `R.lmvs`),
(2) right (`e ⊆ rightVerts`, not inside `R.rmvs`),
(3) middle (`e ⊆ middleVerts`),
and these three edge sets are pairwise disjoint! -/
theorem edge_partition_trichotomy {n : ℕ} (R : Ribbon n) (e : NonDiagEdge n) (he : e ∈ R.E) :
    let RL := reachableAvoiding R.simpleGraph R.A R.lmvs
    let RR := reachableAvoiding R.simpleGraph R.B R.rmvs
    ((∃ x ∈ e.1, x ∈ RL) ∧ (∀ y ∈ e.1, y ∈ RL ∪ R.lmvs)) ∨
    ((∃ x ∈ e.1, x ∈ RR) ∧ (∀ y ∈ e.1, y ∈ RR ∪ R.rmvs)) ∨
    (∀ y ∈ e.1, y ∉ RL ∧ y ∉ RR) := by
  intro RL RR
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have huv : R.simpleGraph.Adj u v :=
      Ribbon.simpleGraph_adj.mpr ⟨Sym2.mk_isDiag_iff.not.mp hs, he⟩
    have hvu : R.simpleGraph.Adj v u := huv.symm
    by_cases huL : u ∈ RL
    · left
      refine ⟨⟨u, Sym2.mem_mk_left u v, huL⟩, ?_⟩
      intro y hy
      rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact Finset.mem_union_left _ huL
      · by_cases hvS : y ∈ R.lmvs
        · exact Finset.mem_union_right _ hvS
        · exact Finset.mem_union_left _ (mem_reachableAvoiding_of_adj huL huv hvS)
    · by_cases hvL : v ∈ RL
      · left
        refine ⟨⟨v, Sym2.mem_mk_right u v, hvL⟩, ?_⟩
        intro y hy
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · by_cases huS : y ∈ R.lmvs
          · exact Finset.mem_union_right _ huS
          · exact Finset.mem_union_left _ (mem_reachableAvoiding_of_adj hvL hvu huS)
        · exact Finset.mem_union_left _ hvL
      · by_cases huR : u ∈ RR
        · right; left
          refine ⟨⟨u, Sym2.mem_mk_left u v, huR⟩, ?_⟩
          intro y hy
          rcases Sym2.mem_iff.mp hy with rfl | rfl
          · exact Finset.mem_union_left _ huR
          · by_cases hvS : y ∈ R.rmvs
            · exact Finset.mem_union_right _ hvS
            · exact Finset.mem_union_left _ (mem_reachableAvoiding_of_adj huR huv hvS)
        · by_cases hvR : v ∈ RR
          · right; left
            refine ⟨⟨v, Sym2.mem_mk_right u v, hvR⟩, ?_⟩
            intro y hy
            rcases Sym2.mem_iff.mp hy with rfl | rfl
            · by_cases huS : y ∈ R.rmvs
              · exact Finset.mem_union_right _ huS
              · exact Finset.mem_union_left _ (mem_reachableAvoiding_of_adj hvR hvu huS)
            · exact Finset.mem_union_left _ hvR
          · right; right
            intro y hy
            rcases Sym2.mem_iff.mp hy with rfl | rfl
            · exact ⟨huL, huR⟩
            · exact ⟨hvL, hvR⟩

/-- Helper: no edge of `R` meets both `reachableAvoiding A lmvs` and `reachableAvoiding B rmvs`. -/
private lemma not_edge_both_reach {n : ℕ} (R : Ribbon n) {e : NonDiagEdge n} (heR : e ∈ R.E)
    (hL : ∃ x ∈ e.1, x ∈ reachableAvoiding R.simpleGraph R.A R.lmvs)
    (hR : ∃ x ∈ e.1, x ∈ reachableAvoiding R.simpleGraph R.B R.rmvs) : False := by
  have hstep : ∀ {u v : Fin n}, R.simpleGraph.Adj u v →
      u ∈ reachableAvoiding R.simpleGraph R.A R.lmvs →
      v ∈ reachableAvoiding R.simpleGraph R.B R.rmvs → False := fun {u v} huv huL hvR ↦ by
    by_cases hvL : v ∈ R.lmvs
    · obtain ⟨b, hb, w, hw⟩ := mem_reachableAvoiding.mp hvR
      have hLmvs := (isLeftmostMVS_lmvs R.simpleGraph R.A R.B).1
      have hLmvs_c : IsMinVertexSep R.simpleGraph R.B R.A R.lmvs :=
        ⟨isVertexSep_comm.mp hLmvs.1, by rw [mvsCard_comm]; exact hLmvs.2⟩
      obtain ⟨z, hz, hzR⟩ :=
        (isRightmostMVS_rmvs R.simpleGraph R.A R.B).2 R.lmvs hLmvs_c b hb v hvL w
      exact hw z hz hzR
    · exact Finset.disjoint_left.mp (disjoint_leftReach_rightReach R)
        (mem_reachableAvoiding_of_adj huL huv hvL) hvR
  obtain ⟨a, hae, haL⟩ := hL; obtain ⟨x, hxe, hxR⟩ := hR
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ p q =>
    have hpq : R.simpleGraph.Adj p q :=
      Ribbon.simpleGraph_adj.mpr ⟨Sym2.mk_isDiag_iff.not.mp hs, heR⟩
    rcases Sym2.mem_iff.mp hae with rfl | rfl <;> rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_leftReach_rightReach R) haL hxR
    · exact hstep hpq haL hxR
    · exact hstep hpq.symm haL hxR
    · exact Finset.disjoint_left.mp (disjoint_leftReach_rightReach R) haL hxR

/-- Canonical left ribbon `L` in the decomposition `R = L ∘ T ∘ L'ᵀ`. -/
@[expose] noncomputable def leftPart {n : ℕ} (R : Ribbon n) : Ribbon n := by
  classical
  let RL := reachableAvoiding R.simpleGraph R.A R.lmvs
  exact
    { V := R.leftVerts
      E := R.E.filter fun e ↦ ∃ x ∈ e.1, x ∈ RL
      A := R.A
      B := R.lmvs
      hA := fun a ha ↦ by
        by_cases haS : a ∈ R.lmvs
        · exact Finset.mem_union_right _ haS
        · exact Finset.mem_union_left _ (sdiff_subset_reachableAvoiding _ _ _
            (Finset.mem_sdiff.mpr ⟨ha, haS⟩))
      hB := Finset.subset_union_right
      hE := fun e he v hv ↦ by
        obtain ⟨heR, hex⟩ := Multiset.mem_filter.mp he
        rcases edge_partition_trichotomy R e heR with ⟨_, hall⟩ | ⟨hR, _⟩ | hno
        · exact hall v hv
        · exact (not_edge_both_reach R heR hex hR).elim
        · obtain ⟨x, hxe, hxL⟩ := hex; exact ((hno x hxe).1 hxL).elim }

/-- Vertex set of `R.leftPart`. -/
@[simp] theorem leftPart_V {n : ℕ} (R : Ribbon n) : R.leftPart.V = R.leftVerts := rfl

/-- Left boundary of `R.leftPart`. -/
@[simp] theorem leftPart_A {n : ℕ} (R : Ribbon n) : R.leftPart.A = R.A := rfl

/-- Right boundary of `R.leftPart`. -/
@[simp] theorem leftPart_B {n : ℕ} (R : Ribbon n) : R.leftPart.B = R.lmvs := rfl

/-- Edge multiset of `R.leftPart`. -/
theorem leftPart_E {n : ℕ} (R : Ribbon n) : R.leftPart.E =
    R.E.filter fun e ↦ ∃ x ∈ e.1, x ∈ reachableAvoiding R.simpleGraph R.A R.lmvs := by
  classical unfold leftPart; dsimp only

/-- Canonical right-side left ribbon `L'` (whose transpose is the right part of `R`). -/
@[expose] noncomputable def rightPart {n : ℕ} (R : Ribbon n) : Ribbon n :=
  R.transpose.leftPart

/-- Formula for `R.rightPart`. -/
theorem rightPart_eq {n : ℕ} (R : Ribbon n) : R.rightPart = R.transpose.leftPart := rfl

/-- Canonical middle ribbon `T` in the decomposition `R = L ∘ T ∘ L'ᵀ`. -/
@[expose] noncomputable def middlePart {n : ℕ} (R : Ribbon n) : Ribbon n := by
  classical
  let RL := reachableAvoiding R.simpleGraph R.A R.lmvs
  let RR := reachableAvoiding R.simpleGraph R.B R.rmvs
  exact
    { V := R.middleVerts
      E := R.E.filter fun e ↦ ∀ x ∈ e.1, x ∉ RL ∧ x ∉ RR
      A := R.lmvs
      B := R.rmvs
      hA := fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hx)
      hB := Finset.subset_union_right
      hE := fun e he v hv ↦ by
        obtain ⟨heR, hno⟩ := Multiset.mem_filter.mp he
        have hvV : v ∈ R.V := R.hE e heR v hv
        have hvno := hno v hv
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        rw [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨hvV, fun h ↦ h.elim hvno.1 hvno.2⟩ }

/-- Vertex set of `R.middlePart`. -/
@[simp] theorem middlePart_V {n : ℕ} (R : Ribbon n) : R.middlePart.V = R.middleVerts := rfl

/-- Left boundary of `R.middlePart`. -/
@[simp] theorem middlePart_A {n : ℕ} (R : Ribbon n) : R.middlePart.A = R.lmvs := rfl

/-- Right boundary of `R.middlePart`. -/
@[simp] theorem middlePart_B {n : ℕ} (R : Ribbon n) : R.middlePart.B = R.rmvs := rfl

/-- Edge multiset of `R.middlePart`. -/
theorem middlePart_E {n : ℕ} (R : Ribbon n) : R.middlePart.E = R.E.filter fun e ↦ ∀ x ∈ e.1,
    x ∉ reachableAvoiding R.simpleGraph R.A R.lmvs ∧
    x ∉ reachableAvoiding R.simpleGraph R.B R.rmvs := by
  classical unfold middlePart; dsimp only

/-- `R.leftPart.B = R.middlePart.A`. -/
theorem leftPart_B_eq_middlePart_A {n : ℕ} (R : Ribbon n) : R.leftPart.B = R.middlePart.A := by
  simp [leftPart, middlePart]

/-- `R.middlePart.B = R.rightPart.transpose.A`. -/
theorem middlePart_B_eq_rightPart_transpose_A {n : ℕ} (R : Ribbon n) :
    R.middlePart.B = R.rightPart.transpose.A := by
  change R.rmvs = R.transpose.lmvs
  exact (transpose_lmvs R).symm

/-- **Proposition (`lem:shape-decomposition`, ribbon form)**:
every proper ribbon `R` decomposes into `R = R.leftPart ∘ R.middlePart ∘ R.rightPartᵀ`, where the
three parts are properly composable, `R.leftPart` and `R.rightPart` are left ribbons, and
`R.middlePart` is a proper middle ribbon (`norm-bounds-and-factoring.tex:242-251`). -/
theorem ribbon_decomposition_eq {n : ℕ} (R : Ribbon n) :
    Ribbon.comp (Ribbon.comp R.leftPart R.middlePart (leftPart_B_eq_middlePart_A R))
      R.rightPart.transpose (middlePart_B_eq_rightPart_transpose_A R) = R := by
  classical
  have hRL_V : reachableAvoiding R.simpleGraph R.A R.lmvs ⊆ R.V := fun x hx ↦ by
    obtain ⟨a, ha, w, _⟩ := mem_reachableAvoiding.mp hx
    exact walk_mem_V R (R.hA ha) w x w.end_mem_support
  have hRR_V : reachableAvoiding R.simpleGraph R.B R.rmvs ⊆ R.V := fun x hx ↦ by
    obtain ⟨b, hb, w, _⟩ := mem_reachableAvoiding.mp hx
    exact walk_mem_V R (R.hB hb) w x w.end_mem_support
  have hright_V : R.rightPart.transpose.V =
    reachableAvoiding R.simpleGraph R.B R.rmvs ∪ R.rmvs := by
    simp only [rightPart, leftPart, leftVerts, transpose_simpleGraph, transpose_lmvs]
    rfl
  have hright_E : R.rightPart.transpose.E =
      R.E.filter fun e ↦ ∃ x ∈ e.1, x ∈ reachableAvoiding R.simpleGraph R.B R.rmvs := by
    simp only [rightPart, leftPart, transpose_simpleGraph, transpose_lmvs]
    rfl
  have hV : (R.leftPart.V ∪ R.middlePart.V) ∪ R.rightPart.transpose.V = R.V := by
    rw [hright_V]
    ext x
    simp only [leftPart, middlePart, leftVerts, middleVerts, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (((hL | hLm) | ((⟨hV, _⟩ | hLm) | hRm)) | (hR | hRm))
      · exact hRL_V hL
      · exact R.lmvs_subset_V hLm
      · exact hV
      · exact R.lmvs_subset_V hLm
      · exact R.rmvs_subset_V hRm
      · exact hRR_V hR
      · exact R.rmvs_subset_V hRm
    · intro hxV
      by_cases hxL : x ∈ reachableAvoiding R.simpleGraph R.A R.lmvs
      · exact Or.inl (Or.inl (Or.inl hxL))
      · by_cases hxR : x ∈ reachableAvoiding R.simpleGraph R.B R.rmvs
        · exact Or.inr (Or.inl hxR)
        · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨hxV, fun h ↦ h.elim hxL hxR⟩)))
  have hE : (R.leftPart.E + R.middlePart.E) + R.rightPart.transpose.E = R.E := by
    let RL := reachableAvoiding R.simpleGraph R.A R.lmvs
    let RR := reachableAvoiding R.simpleGraph R.B R.rmvs
    have hdisj_LR : ∀ e ∈ R.E, ¬ ((∃ x ∈ e.1, x ∈ RL) ∧ (∃ x ∈ e.1, x ∈ RR)) :=
      fun _ heR ⟨hL, hR⟩ ↦ not_edge_both_reach R heR hL hR
    rw [hright_E]
    ext e
    simp only [Multiset.count_add, leftPart, middlePart, Multiset.count_filter]
    by_cases heR : e ∈ R.E
    · by_cases hL : ∃ x ∈ e.1, x ∈ RL
      · have hnotR : ¬ ∃ x ∈ e.1, x ∈ RR := fun hR ↦ hdisj_LR e heR ⟨hL, hR⟩
        have hnotM : ¬ ∀ x ∈ e.1, x ∉ RL ∧ x ∉ RR := fun h ↦ let ⟨x, hx, hxL⟩ := hL; (h x hx).1 hxL
        simp [RL, RR, hL, hnotR, hnotM]
      · by_cases hR : ∃ x ∈ e.1, x ∈ RR
        · have hnotM : ¬ ∀ x ∈ e.1, x ∉ RL ∧ x ∉ RR :=
            fun h ↦ let ⟨x, hx, hxR⟩ := hR; (h x hx).2 hxR
          simp [RL, RR, hL, hR, hnotM]
        · have hM : ∀ x ∈ e.1, x ∉ RL ∧ x ∉ RR :=
            fun x hx ↦ ⟨fun hxL ↦ hL ⟨x, hx, hxL⟩, fun hxR ↦ hR ⟨x, hx, hxR⟩⟩
          simp only [RL, RR] at hL hR hM
          rw [ite_eq_right hL, ite_eq_left hM, ite_eq_right hR]
          omega
    · have h0 : Multiset.count e R.E = 0 := Multiset.count_eq_zero.mpr heR
      simp [h0]
  exact Ribbon.ext hV hE rfl rfl

/-- Helper: any walk in `R` from `R.A` staying outside `R.lmvs` (except possibly at its endpoint)
admits a walk in `R.leftPart` with support contained in `w.support`. -/
theorem walk_to_leftPart {n : ℕ} (R : Ribbon n) {a x : Fin n} (ha : a ∈ R.A)
    (w : R.simpleGraph.Walk a x) (hw : ∀ z ∈ w.support, z ≠ x → z ∉ R.lmvs) :
    ∃ w' : R.leftPart.simpleGraph.Walk a x, ∀ z ∈ w'.support, z ∈ w.support := by
  classical
  have hprefix' : ∀ {u v : Fin n} (p : R.simpleGraph.Walk u v),
      (∀ z ∈ p.support.dropLast, z ∉ R.lmvs) →
      (p.Nil ∨ u ∈ reachableAvoiding R.simpleGraph R.A R.lmvs) →
      ∃ p' : R.leftPart.simpleGraph.Walk u v, p'.support = p.support := by
    intro u v p hp hu
    induction p with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons u b c hub p' ih =>
      have huR : u ∈ reachableAvoiding R.simpleGraph R.A R.lmvs := by
        rcases hu with hnil | hR
        · cases hnil
        · exact hR
      have hubL : R.leftPart.simpleGraph.Adj u b := by
        rw [Ribbon.simpleGraph_adj]
        refine ⟨(Ribbon.simpleGraph_adj.mp hub).1, ?_⟩
        simp only [leftPart, Multiset.mem_filter]
        exact ⟨(Ribbon.simpleGraph_adj.mp hub).2, u, Sym2.mem_mk_left u b, huR⟩
      have hp'dl : ∀ z ∈ p'.support.dropLast, z ∉ R.lmvs := by
        intro z hz
        apply hp z
        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil
          (SimpleGraph.Walk.support_ne_nil p')]
        exact List.mem_cons_of_mem u hz
      have hb_case : p'.Nil ∨ b ∈ reachableAvoiding R.simpleGraph R.A R.lmvs := by
        cases p' with
        | nil => exact Or.inl SimpleGraph.Walk.Nil.nil
        | cons _ q' =>
          right
          have hbnot : b ∉ R.lmvs := hp'dl b (by
            rw [SimpleGraph.Walk.support_cons,
              List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q')]
            exact List.mem_cons_self)
          exact mem_reachableAvoiding_of_adj huR hub hbnot
      obtain ⟨q', hq'⟩ := ih hp'dl hb_case
      exact ⟨SimpleGraph.Walk.cons hubL q', by simp [hq']⟩
  set p := w.toPath.1
  have hp_dl : ∀ z ∈ p.support.dropLast, z ∉ R.lmvs := by
    intro z hz
    have hzw : z ∈ w.support :=
      SimpleGraph.Walk.support_toPath_subset_support w (List.dropLast_subset _ hz)
    have hzx : z ≠ x := by
      intro hEq; subst hEq
      have hnd := w.toPath.2.support_nodup
      have hne := SimpleGraph.Walk.support_ne_nil p
      have hsplit : p.support = p.support.dropLast ++ [p.support.getLast hne] :=
        (List.dropLast_append_getLast hne).symm
      have hlast : p.support.getLast hne = z := SimpleGraph.Walk.getLast_support p
      rw [hsplit, hlast, List.nodup_append] at hnd
      exact hnd.2.2 z hz z (List.mem_singleton_self z) rfl
    exact hw z hzw hzx
  have ha_case : p.Nil ∨ a ∈ reachableAvoiding R.simpleGraph R.A R.lmvs := by
    cases hp0 : p with
    | nil => exact Or.inl SimpleGraph.Walk.Nil.nil
    | cons _ q' =>
      right
      have hanot : a ∉ R.lmvs := by
        have := hp_dl a
        rw [hp0] at this
        exact this (by
          rw [SimpleGraph.Walk.support_cons,
            List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q')]
          exact List.mem_cons_self)
      exact sdiff_subset_reachableAvoiding _ _ _ (Finset.mem_sdiff.mpr ⟨ha, hanot⟩)
  obtain ⟨p', hp'⟩ := hprefix' p hp_dl ha_case
  exact ⟨p', fun z hz ↦ SimpleGraph.Walk.support_toPath_subset_support w (hp' ▸ hz)⟩

/-- Every walk in `R.leftPart` is also a walk in `R`. -/
theorem leftPart_adj_imp {n : ℕ} (R : Ribbon n) {u v : Fin n}
    (h : R.leftPart.simpleGraph.Adj u v) : R.simpleGraph.Adj u v := by
  classical
  rw [Ribbon.simpleGraph_adj] at h ⊢
  exact ⟨h.1, (Multiset.mem_filter.mp h.2).1⟩

/-- Every walk in `R.middlePart` is also a walk in `R`. -/
theorem middlePart_adj_imp {n : ℕ} (R : Ribbon n) {u v : Fin n}
    (h : R.middlePart.simpleGraph.Adj u v) : R.simpleGraph.Adj u v := by
  classical
  rw [Ribbon.simpleGraph_adj] at h ⊢
  exact ⟨h.1, (Multiset.mem_filter.mp h.2).1⟩

/-- `R.leftPart` is a left ribbon whenever `R` is proper. -/
theorem leftPart_isLeft {n : ℕ} {R : Ribbon n} (hprop : R.IsProper) : R.leftPart.IsLeft := by
  classical
  have hLmvs := isLeftmostMVS_lmvs R.simpleGraph R.A R.B
  have hmvs_eq : mvsCard R.leftPart.simpleGraph R.A R.lmvs = R.lmvs.card := by
    apply le_antisymm
    · exact mvsCard_le_right _ _ _
    · -- Any separator `S` of `R.leftPart` between `R.A` and `R.lmvs` separates `R.A` and `R.B`
      obtain ⟨S, hSsep, hScard⟩ := exists_mvs R.leftPart.simpleGraph R.A R.lmvs
      have hSsep_R : IsVertexSep R.simpleGraph R.A R.B S := by
        intro a ha b hb w
        obtain ⟨s, hsL, p, _, hp_av, hp_sub, _⟩ := walk_first_hit w (hLmvs.1.1 a ha b hb w)
        obtain ⟨p', hp'_sub⟩ := walk_to_leftPart R ha p hp_av
        obtain ⟨x, hx, hxS⟩ := hSsep a ha s hsL p'
        exact ⟨x, hp_sub x (hp'_sub x hx), hxS⟩
      rw [← hScard]
      change (Papers.arxiv_2111_09250.lmvs R.simpleGraph R.A R.B).card ≤ S.card
      rw [hLmvs.1.2]
      exact mvsCard_le_card hSsep_R
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Properness: filtering preserves `Nodup`
    exact Ribbon.isProper_iff.mpr ((Ribbon.isProper_iff.mp hprop).filter _)
  · -- Unique MVS = `R.lmvs`
    intro S hSV
    change IsMinVertexSep R.leftPart.simpleGraph R.A R.lmvs S ↔ S = R.lmvs
    constructor
    · rintro ⟨hSsep, hScard⟩
      rw [hmvs_eq] at hScard
      -- `S` is also an MVS of `R` between `R.A` and `R.B`, AND `S` separates `R.A` from `R.lmvs`
      have hSsep_R : IsVertexSep R.simpleGraph R.A R.B S := by
        intro a ha b hb w
        obtain ⟨s, hsL, p, _, hp_av, hp_sub, _⟩ := walk_first_hit w (hLmvs.1.1 a ha b hb w)
        obtain ⟨p', hp'_sub⟩ := walk_to_leftPart R ha p hp_av
        obtain ⟨x, hx, hxS⟩ := hSsep a ha s hsL p'
        exact ⟨x, hp_sub x (hp'_sub x hx), hxS⟩
      have hSmvs_R : IsMinVertexSep R.simpleGraph R.A R.B S := ⟨hSsep_R, hScard.trans hLmvs.1.2⟩
      -- Every `s ∈ R.lmvs` is in `leftFrontier R.simpleGraph R.A R.lmvs`
      have hsub : R.lmvs ⊆ S := by
        intro s hsL
        have hfr := leftFrontier_eq_self_of_isMVS hLmvs.1
        change s ∈ Papers.arxiv_2111_09250.lmvs R.simpleGraph R.A R.B at hsL
        rw [← hfr] at hsL
        obtain ⟨hsL', a, ha, w, hw⟩ := mem_leftFrontier.mp hsL
        obtain ⟨w', hw'_sub⟩ := walk_to_leftPart R ha w hw
        set p₀ := w'.toPath.1
        have hp₀_nd : p₀.support.Nodup := w'.toPath.2.support_nodup
        have hp₀_sub : ∀ z ∈ p₀.support, z ∈ w.support :=
          fun z hz ↦ hw'_sub z (SimpleGraph.Walk.support_toPath_subset_support w' hz)
        obtain ⟨x, hx, hxS⟩ := hSsep a ha s hsL' p₀
        by_cases hxs : x = s
        · exact hxs ▸ hxS
        · exfalso
          set q := p₀.takeUntil x hx
          have hs_not_q : s ∉ q.support := by
            have hspec := p₀.take_spec hx
            have hs_tail : s ∈ (p₀.dropUntil x hx).support.tail := by
              cases hd : p₀.dropUntil x hx with
              | nil => exact (hxs rfl).elim
              | cons _ d' =>
                simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
                exact d'.end_mem_support
            have hsupp : p₀.support = q.support ++ (p₀.dropUntil x hx).support.tail := by
              have h1 := congrArg SimpleGraph.Walk.support hspec
              rw [SimpleGraph.Walk.support_append] at h1
              exact h1.symm
            rw [hsupp, List.nodup_append] at hp₀_nd
            intro hs_in
            exact hp₀_nd.2.2 s hs_in s hs_tail rfl
          let qR : R.simpleGraph.Walk a x :=
            q.map { toFun := id, map_rel' := fun huv ↦ leftPart_adj_imp R huv }
          obtain ⟨z, hz, hzL⟩ := hLmvs.2 S hSmvs_R a ha x hxS qR
          have hzq : z ∈ q.support := by
            simpa [qR, SimpleGraph.Walk.support_map] using hz
          have hzw : z ∈ w.support :=
            hp₀_sub z (SimpleGraph.Walk.support_takeUntil_subset_support p₀ hx hzq)
          have hzs : z ≠ s := fun hEq ↦ hs_not_q (hEq ▸ hzq)
          exact hw z hzw hzs hzL
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hScard])).symm
    · rintro rfl
      exact ⟨isVertexSep_right _ _ _, hmvs_eq.symm⟩
  · -- No edges inside `R.lmvs`
    intro e he hall
    obtain ⟨_, x, hxe, hxRL⟩ := Multiset.mem_filter.mp he
    exact notMem_of_mem_reachableAvoiding hxRL (hall x hxe)
  · -- Every vertex in `R.leftPart.V \ R.lmvs` reaches `R.A` avoiding `R.lmvs` in `R.leftPart`
    intro x hxV hxnotB
    have hxRL : x ∈ reachableAvoiding R.simpleGraph R.A R.lmvs := by
      simp only [leftPart, leftVerts, Finset.mem_union] at hxV
      exact hxV.resolve_right hxnotB
    obtain ⟨a, ha, w, hw⟩ := mem_reachableAvoiding.mp hxRL
    obtain ⟨w', hw'_sub⟩ := walk_to_leftPart R ha w (fun z hz _ ↦ hw z hz)
    exact mem_reachableAvoiding.mpr ⟨a, ha, w', fun z hz ↦ hw z (hw'_sub z hz)⟩

/-- `R.rightPart` is a left ribbon whenever `R` is proper. -/
theorem rightPart_isLeft {n : ℕ} {R : Ribbon n} (hprop : R.IsProper) : R.rightPart.IsLeft :=
  leftPart_isLeft (R := R.transpose) (by
    rw [Ribbon.isProper_iff]
    change R.E.Nodup
    exact Ribbon.isProper_iff.mp hprop)

/-- `R.middlePart` is a middle ribbon (`R.lmvs` is LMVS and `R.rmvs` is RMVS in `R.middlePart`). -/
theorem middlePart_isMiddle {n : ℕ} (R : Ribbon n) : R.middlePart.IsMiddle := by
  classical
  have hLmvs := isLeftmostMVS_lmvs R.simpleGraph R.A R.B
  have hRmvs := isRightmostMVS_rmvs R.simpleGraph R.A R.B
  -- Any separator `S` of `R.middlePart` between `R.lmvs` and `R.rmvs` is a separator of `R` between
  -- `R.A` and `R.B`!
  have hsep_lift : ∀ S : Finset (Fin n),
      IsVertexSep R.middlePart.simpleGraph R.lmvs R.rmvs S →
      IsVertexSep R.simpleGraph R.A R.B S := by
    intro S hS a ha b hb w
    -- Take last hit on `R.lmvs`? Better: take first hit `s₁ ∈ R.lmvs`? Wait: walk from `a` to `b`
    -- enters `R.lmvs`, then might revisit `RL`! Instead take the LAST vertex on `w` in `RL ∪
    -- R.lmvs`
    -- (it must be in `R.lmvs`, since after it `w` never visits `RL`!) and on the suffix take the
    -- FIRST vertex in `RR ∪ R.rmvs` (it must be in `R.rmvs`, since before it `w` never visits
    -- `RR`!)!
    -- Every edge of that middle subwalk has BOTH endpoints outside `RL ∪ RR`, hence lies in
    -- `R.middlePart`!
    let RL := reachableAvoiding R.simpleGraph R.A R.lmvs
    let RR := reachableAvoiding R.simpleGraph R.B R.rmvs
    have hhitL : ∃ v ∈ w.reverse.support, v ∈ RL ∪ R.lmvs := by
      obtain ⟨s, hs, hsL⟩ := hLmvs.1.1 a ha b hb w
      exact ⟨s, by simpa [SimpleGraph.Walk.support_reverse] using hs, Finset.mem_union_right _ hsL⟩
    obtain ⟨u, huU, p_rev, _, hp_av, hp_sub, _⟩ := walk_first_hit w.reverse hhitL
    -- `p := p_rev.reverse : Walk u b` avoids `RL ∪ R.lmvs` at every vertex other than `u`!
    set p := p_rev.reverse
    have huL : u ∈ R.lmvs := by
      rcases Finset.mem_union.mp huU with huRL | huL
      · -- If `u = b`, then `b ∈ RL`, impossible since `R.lmvs` separates `A` and `B`.
        -- If `u ≠ b`, the first step `u → v` of `p` has `v ∉ RL ∪ R.lmvs`, contradicting closure
        -- of `RL`.
        exfalso
        cases hp : p with
        | nil =>
          exact Finset.disjoint_left.mp
            (disjoint_reachableAvoiding_of_isVertexSep hLmvs.1.1) huRL hb
        | @cons _ v _ huv p' =>
          have hv_not : v ∉ RL ∪ R.lmvs := by
            -- Wait: if `v = u`? No, `huv : Adj u v` so `v ≠ u`!
            have hv_mem : v ∈ p_rev.support := by
              have : v ∈ p.support := by rw [hp]; simp
              simpa [p, SimpleGraph.Walk.support_reverse] using this
            exact hp_av v hv_mem huv.ne.symm
          have hvL : v ∈ RL := mem_reachableAvoiding_of_adj huRL huv
            (fun h ↦ hv_not (Finset.mem_union_right _ h))
          exact hv_not (Finset.mem_union_left _ hvL)
      · exact huL
    -- Now on `p : Walk u b`, take FIRST hit on `RR ∪ R.rmvs`!
    have hhitR : ∃ v ∈ p.support, v ∈ RR ∪ R.rmvs := by
      by_cases hbR : b ∈ R.rmvs
      · exact ⟨b, p.end_mem_support, Finset.mem_union_right _ hbR⟩
      · exact ⟨b, p.end_mem_support, Finset.mem_union_left _
          (sdiff_subset_reachableAvoiding _ _ _ (Finset.mem_sdiff.mpr ⟨hb, hbR⟩))⟩
    obtain ⟨v, hvU, q, _, hq_av, hq_sub, _⟩ := walk_first_hit p hhitR
    have hvR : v ∈ R.rmvs := by
      rcases Finset.mem_union.mp hvU with hvRR | hvR
      · exfalso
        cases hq : q.reverse with
        | nil =>
          obtain ⟨b', hb', w', hw'⟩ := mem_reachableAvoiding.mp hvRR
          have hLmvs_c : IsMinVertexSep R.simpleGraph R.B R.A R.lmvs :=
            ⟨isVertexSep_comm.mp hLmvs.1.1, by rw [mvsCard_comm]; exact hLmvs.1.2⟩
          obtain ⟨z, hz, hzR⟩ := hRmvs.2 R.lmvs hLmvs_c b' hb' u huL w'
          exact hw' z hz hzR
        | @cons _ y _ hvy q' =>
          have hy_mem : y ∈ q.support := by
            have : y ∈ q.reverse.support := by rw [hq]; simp
            simpa [SimpleGraph.Walk.support_reverse] using this
          have hy_not : y ∉ RR ∪ R.rmvs := hq_av y hy_mem hvy.ne.symm
          have hyRR : y ∈ RR := mem_reachableAvoiding_of_adj hvRR hvy
            (fun h ↦ hy_not (Finset.mem_union_right _ h))
          exact hy_not (Finset.mem_union_left _ hyRR)
      · exact hvR
    -- Every vertex of `q` avoids BOTH `RL` and `RR`!
    have hq_mid : ∀ z ∈ q.support, z ∉ RL ∧ z ∉ RR := by
      intro z hz
      have hzp : z ∈ p.support := hq_sub z hz
      have hz_rev : z ∈ p_rev.support := by simpa [p, SimpleGraph.Walk.support_reverse] using hzp
      constructor
      · by_cases hzu : z = u
        · exact fun huRL ↦ notMem_of_mem_reachableAvoiding (hzu ▸ huRL) huL
        · exact fun hzRL ↦ hp_av z hz_rev hzu (Finset.mem_union_left _ hzRL)
      · by_cases hzv : z = v
        · exact fun hvRR ↦ notMem_of_mem_reachableAvoiding (hzv ▸ hvRR) hvR
        · exact fun hzRR ↦ hq_av z hz hzv (Finset.mem_union_left _ hzRR)
    -- Therefore `q` lifts directly to a walk `q'` in `R.middlePart`!
    have hlift : ∀ {x y : Fin n} (r : R.simpleGraph.Walk x y),
        (∀ z ∈ r.support, z ∉ RL ∧ z ∉ RR) →
        ∃ r' : R.middlePart.simpleGraph.Walk x y, r'.support = r.support := by
      intro x y r hr
      induction r with
      | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons x y z hxy r' ih =>
        have hxyM : R.middlePart.simpleGraph.Adj x y := by
          rw [Ribbon.simpleGraph_adj]
          refine ⟨(Ribbon.simpleGraph_adj.mp hxy).1,
            Multiset.mem_filter.mpr ⟨(Ribbon.simpleGraph_adj.mp hxy).2, ?_⟩⟩
          intro t ht
          rcases Sym2.mem_iff.mp ht with rfl | rfl
          · exact hr t (SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons hxy r'))
          · exact hr t (by simp [SimpleGraph.Walk.support_cons])
        obtain ⟨r'', hr''⟩ := ih (fun t ht ↦ hr t (by simp [SimpleGraph.Walk.support_cons, ht]))
        exact ⟨SimpleGraph.Walk.cons hxyM r'', by simp [hr'']⟩
    obtain ⟨q', hq'⟩ := hlift q hq_mid
    obtain ⟨s, hs, hsS⟩ := hS u huL v hvR q'
    have hsw : s ∈ w.support := by
      have hsp : s ∈ p.support := hq_sub s (hq' ▸ hs)
      have hs_rev : s ∈ p_rev.support := by simpa [p, SimpleGraph.Walk.support_reverse] using hsp
      have := hp_sub s hs_rev
      simpa [SimpleGraph.Walk.support_reverse] using this
    exact ⟨s, hsw, hsS⟩
  have hmvs_mid : mvsCard R.middlePart.simpleGraph R.lmvs R.rmvs = R.lmvs.card := by
    apply le_antisymm
    · exact mvsCard_le_left _ _ _
    · obtain ⟨S, hSsep, hScard⟩ := exists_mvs R.middlePart.simpleGraph R.lmvs R.rmvs
      rw [← hScard]
      change (Papers.arxiv_2111_09250.lmvs R.simpleGraph R.A R.B).card ≤ S.card
      rw [hLmvs.1.2]
      exact mvsCard_le_card (hsep_lift S hSsep)
  have hcard_eq : R.rmvs.card = R.lmvs.card := by
    change (Papers.arxiv_2111_09250.rmvs R.simpleGraph R.A R.B).card =
      (Papers.arxiv_2111_09250.lmvs R.simpleGraph R.A R.B).card
    rw [hLmvs.1.2, hRmvs.1.2, mvsCard_comm]
  constructor
  · refine ⟨⟨isVertexSep_left _ _ _, hmvs_mid.symm⟩, fun _ _ ↦ isVertexSep_left _ _ _⟩
  · refine ⟨⟨isVertexSep_left _ _ _, ?_⟩, fun _ _ ↦ isVertexSep_left _ _ _⟩
    change R.rmvs.card = mvsCard R.middlePart.simpleGraph R.rmvs R.lmvs
    rw [mvsCard_comm, hmvs_mid, hcard_eq]

/-- **Proposition (`prop:middle-shape-connectivity`, ribbon form)**:
if every vertex of `R` has a path in `R` to `R.A ∪ R.B`, then every vertex of `R.middlePart` has a
path in `R.middlePart` to `R.lmvs` and a path to `R.rmvs`
(`norm-bounds-and-factoring.tex:254-270`). -/
theorem middlePart_connected {n : ℕ} (R : Ribbon n)
    (hconn : ∀ v ∈ R.V, ∃ b ∈ R.A ∪ R.B, R.simpleGraph.Reachable v b) :
    ∀ v ∈ R.middlePart.V,
      (∃ u ∈ R.lmvs, R.middlePart.simpleGraph.Reachable v u) ∧
      (∃ w ∈ R.rmvs, R.middlePart.simpleGraph.Reachable v w) := by
  classical
  let RL := reachableAvoiding R.simpleGraph R.A R.lmvs
  let RR := reachableAvoiding R.simpleGraph R.B R.rmvs
  have hmid := middlePart_isMiddle R
  have hLtoR : ∀ u ∈ R.lmvs, ∃ w ∈ R.rmvs, R.middlePart.simpleGraph.Reachable u w := by
    intro u hu
    by_contra hno; push Not at hno
    have hsep : IsVertexSep R.middlePart.simpleGraph R.lmvs R.rmvs (R.lmvs.erase u) := by
      intro a ha b hb walk
      by_cases hau : a = u
      · subst hau; exact (hno b hb ⟨walk⟩).elim
      · exact ⟨a, walk.start_mem_support, Finset.mem_erase.mpr ⟨hau, ha⟩⟩
    have hle := mvsCard_le_card hsep
    have hcardL : R.lmvs.card = mvsCard R.middlePart.simpleGraph R.lmvs R.rmvs := hmid.1.1.2
    rw [Finset.card_erase_of_mem hu, ← hcardL] at hle
    have hpos : 0 < R.lmvs.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hRtoL : ∀ w ∈ R.rmvs, ∃ u ∈ R.lmvs, R.middlePart.simpleGraph.Reachable w u := by
    intro w hw
    by_contra hno; push Not at hno
    have hsep : IsVertexSep R.middlePart.simpleGraph R.rmvs R.lmvs (R.rmvs.erase w) := by
      intro a ha b hb walk
      by_cases haw : a = w
      · subst haw; exact (hno b hb ⟨walk⟩).elim
      · exact ⟨a, walk.start_mem_support, Finset.mem_erase.mpr ⟨haw, ha⟩⟩
    have hle := mvsCard_le_card hsep
    have hcardR : R.rmvs.card = mvsCard R.middlePart.simpleGraph R.rmvs R.lmvs := hmid.2.1.2
    rw [Finset.card_erase_of_mem hw, ← hcardR] at hle
    have hpos : 0 < R.rmvs.card := Finset.card_pos.mpr ⟨w, hw⟩
    omega
  intro v hv
  -- Suffices to show `v` reaches `R.lmvs ∪ R.rmvs` in `R.middlePart`
  have hreach_bd : ∃ s ∈ R.lmvs ∪ R.rmvs, R.middlePart.simpleGraph.Reachable v s := by
    by_cases hvB : v ∈ R.lmvs ∪ R.rmvs
    · exact ⟨v, hvB, SimpleGraph.Reachable.rfl⟩
    · have hvV : v ∈ R.V := by
        simp only [middlePart, middleVerts, Finset.mem_union, Finset.mem_sdiff] at hv
        rcases hv with (⟨hvV, _⟩ | hvL) | hvR
        · exact hvV
        · exact R.lmvs_subset_V hvL
        · exact R.rmvs_subset_V hvR
      have hv_notLR : v ∉ RL ∧ v ∉ RR := by
        simp only [middlePart, middleVerts, Finset.mem_union, Finset.mem_sdiff] at hv hvB
        rcases hv with (⟨_, hnot⟩ | hvL) | hvR
        · exact ⟨fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr h)⟩
        · exact (hvB (Or.inl hvL)).elim
        · exact (hvB (Or.inr hvR)).elim
      obtain ⟨b, hb, hvb⟩ := hconn v hvV
      refine hvb.elim fun w ↦ ?_
      -- `w : Walk v b`; since `v ∉ RL ∪ RR` and `b ∈ A ∪ B ⊆ RL ∪ RR ∪ lmvs ∪ rmvs`, take FIRST hit
      -- on `RL ∪ RR ∪ R.lmvs ∪ R.rmvs`!
      have hhit : ∃ x ∈ w.support, x ∈ RL ∪ RR ∪ (R.lmvs ∪ R.rmvs) := by
        refine ⟨b, w.end_mem_support, ?_⟩
        rcases Finset.mem_union.mp hb with hbA | hbB
        · by_cases hbL : b ∈ R.lmvs
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hbL)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (sdiff_subset_reachableAvoiding _ _ _ (Finset.mem_sdiff.mpr ⟨hbA, hbL⟩)))
        · by_cases hbR : b ∈ R.rmvs
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hbR)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (sdiff_subset_reachableAvoiding _ _ _ (Finset.mem_sdiff.mpr ⟨hbB, hbR⟩)))
      obtain ⟨s, hsU, p, _, hp_av, _, _⟩ := walk_first_hit w hhit
      -- `s` MUST lie in `R.lmvs ∪ R.rmvs` (cannot lie in `RL` or `RR`, else its predecessor on `p`
      -- would lie in `RL` or `RR`, contradicting `hp_av`!)
      have hsLR : s ∈ R.lmvs ∪ R.rmvs := by
        by_contra hsnot
        have hs_in : s ∈ RL ∪ RR := by
          rcases Finset.mem_union.mp hsU with h | h
          · exact h
          · exact (hsnot h).elim
        cases hp : p.reverse with
        | nil =>
          rcases Finset.mem_union.mp hs_in with h | h
          · exact hv_notLR.1 h
          · exact hv_notLR.2 h
        | @cons _ y _ hsy _ =>
          have hy_mem : y ∈ p.support := by
            have : y ∈ p.reverse.support := by rw [hp]; simp
            simpa [SimpleGraph.Walk.support_reverse] using this
          have hy_not : y ∉ RL ∪ RR ∪ (R.lmvs ∪ R.rmvs) := hp_av y hy_mem hsy.ne.symm
          rcases Finset.mem_union.mp hs_in with hsL | hsR
          · have hyL : y ∈ RL := mem_reachableAvoiding_of_adj hsL hsy
              (fun h ↦ hy_not (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
            exact hy_not (Finset.mem_union_left _ (Finset.mem_union_left _ hyL))
          · have hyR : y ∈ RR := mem_reachableAvoiding_of_adj hsR hsy
              (fun h ↦ hy_not (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
            exact hy_not (Finset.mem_union_left _ (Finset.mem_union_right _ hyR))
      -- Every vertex of `p` avoids `RL` and `RR` (at `s`, `s ∈ lmvs ∪ rmvs`? Wait: could `s ∈
      -- R.lmvs ∩ RR`?
      -- No! `RR` is disjoint from `R.lmvs` by `hRmvs`, and `RL` is disjoint from `R.rmvs` by
      -- `hLmvs`!)
      have hs_not_RL : s ∉ RL := by
        rcases Finset.mem_union.mp hsLR with hsL | hsR
        · exact fun h ↦ notMem_of_mem_reachableAvoiding h hsL
        · intro hsRL
          obtain ⟨a, ha, wa, hwa⟩ := mem_reachableAvoiding.mp hsRL
          have hRmvs_c : IsMinVertexSep R.simpleGraph R.A R.B R.rmvs :=
            ⟨isVertexSep_comm.mp (isRightmostMVS_rmvs R.simpleGraph R.A R.B).1.1,
              by rw [mvsCard_comm]; exact (isRightmostMVS_rmvs R.simpleGraph R.A R.B).1.2⟩
          obtain ⟨z, hz, hzL⟩ := (isLeftmostMVS_lmvs R.simpleGraph R.A R.B).2 R.rmvs hRmvs_c
            a ha s hsR wa
          exact hwa z hz hzL
      have hs_not_RR : s ∉ RR := by
        rcases Finset.mem_union.mp hsLR with hsL | hsR
        · intro hsRR
          obtain ⟨b', hb', wb, hwb⟩ := mem_reachableAvoiding.mp hsRR
          have hLmvs_c : IsMinVertexSep R.simpleGraph R.B R.A R.lmvs :=
            ⟨isVertexSep_comm.mp (isLeftmostMVS_lmvs R.simpleGraph R.A R.B).1.1,
              by rw [mvsCard_comm]; exact (isLeftmostMVS_lmvs R.simpleGraph R.A R.B).1.2⟩
          obtain ⟨z, hz, hzR⟩ := (isRightmostMVS_rmvs R.simpleGraph R.A R.B).2 R.lmvs hLmvs_c
            b' hb' s hsL wb
          exact hwb z hz hzR
        · exact fun h ↦ notMem_of_mem_reachableAvoiding h hsR
      have hp_mid : ∀ z ∈ p.support, z ∉ RL ∧ z ∉ RR := by
        intro z hz
        by_cases hzs : z = s
        · exact hzs ▸ ⟨hs_not_RL, hs_not_RR⟩
        · have hnot := hp_av z hz hzs
          exact ⟨fun h ↦ hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
            fun h ↦ hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
      have hlift : ∀ {x y : Fin n} (r : R.simpleGraph.Walk x y),
          (∀ z ∈ r.support, z ∉ RL ∧ z ∉ RR) → R.middlePart.simpleGraph.Reachable x y := by
        intro x y r hr
        induction r with
        | nil => exact SimpleGraph.Reachable.rfl
        | @cons x y z hxy r' ih =>
          have hxyM : R.middlePart.simpleGraph.Adj x y := by
            rw [Ribbon.simpleGraph_adj]
            refine ⟨(Ribbon.simpleGraph_adj.mp hxy).1,
              Multiset.mem_filter.mpr ⟨(Ribbon.simpleGraph_adj.mp hxy).2, ?_⟩⟩
            intro t ht
            rcases Sym2.mem_iff.mp ht with rfl | rfl
            · exact hr t (SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons hxy r'))
            · exact hr t (by simp [SimpleGraph.Walk.support_cons])
          exact (SimpleGraph.Adj.reachable hxyM).trans
            (ih fun t ht ↦ hr t (by simp [SimpleGraph.Walk.support_cons, ht]))
      exact ⟨s, hsLR, hlift p hp_mid⟩
  obtain ⟨s, hs, hvs⟩ := hreach_bd
  rcases Finset.mem_union.mp hs with hsL | hsR
  · obtain ⟨w, hwR, hsw⟩ := hLtoR s hsL
    exact ⟨⟨s, hsL, hvs⟩, ⟨w, hwR, hvs.trans hsw⟩⟩
  · obtain ⟨u, huL, hsu⟩ := hRtoL s hsR
    exact ⟨⟨u, huL, hvs.trans hsu⟩, ⟨s, hsR, hvs⟩⟩

/-- In the canonical decomposition `R = R.leftPart ∘ R.middlePart ∘ R.rightPartᵀ`, the factors are
properly composable (`norm-bounds-and-factoring.tex:242-251`). -/
theorem ribbon_decomposition_properlyComposable {n : ℕ} (R : Ribbon n) :
    R.leftPart.ProperlyComposable R.middlePart ∧
    (Ribbon.comp R.leftPart R.middlePart (leftPart_B_eq_middlePart_A R)).ProperlyComposable
      R.rightPart.transpose := by
  classical
  let RL := reachableAvoiding R.simpleGraph R.A R.lmvs
  let RR := reachableAvoiding R.simpleGraph R.B R.rmvs
  have hLmvs := isLeftmostMVS_lmvs R.simpleGraph R.A R.B
  have hRmvs := isRightmostMVS_rmvs R.simpleGraph R.A R.B
  have hRL_disj_rmvs : Disjoint RL R.rmvs := by
    rw [Finset.disjoint_left]
    intro x hxRL hxR
    obtain ⟨a, ha, w, hw⟩ := mem_reachableAvoiding.mp hxRL
    have hRmvs_c : IsMinVertexSep R.simpleGraph R.A R.B R.rmvs :=
      ⟨isVertexSep_comm.mp hRmvs.1.1, by rw [mvsCard_comm]; exact hRmvs.1.2⟩
    obtain ⟨z, hz, hzL⟩ := hLmvs.2 R.rmvs hRmvs_c a ha x hxR w
    exact hw z hz hzL
  have hRR_disj_lmvs : Disjoint RR R.lmvs := by
    rw [Finset.disjoint_left]
    intro x hxRR hxL
    obtain ⟨b, hb, w, hw⟩ := mem_reachableAvoiding.mp hxRR
    have hLmvs_c : IsMinVertexSep R.simpleGraph R.B R.A R.lmvs :=
      ⟨isVertexSep_comm.mp hLmvs.1.1, by rw [mvsCard_comm]; exact hLmvs.1.2⟩
    obtain ⟨z, hz, hzR⟩ := hRmvs.2 R.lmvs hLmvs_c b hb x hxL w
    exact hw z hz hzR
  have hdisj_LR := disjoint_leftReach_rightReach R
  have hright_V : R.rightPart.transpose.V = RR ∪ R.rmvs := by
    simp only [RR, rightPart, leftPart, leftVerts, transpose_simpleGraph, transpose_lmvs]
    rfl
  constructor
  · refine ⟨rfl, ?_⟩
    ext x
    simp only [leftPart, middlePart, leftVerts, middleVerts, Finset.mem_inter, Finset.mem_union,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨hxL | hxLm, ((⟨_, hnot⟩ | hxLm') | hxRm)⟩
      · exact (hnot (Or.inl hxL)).elim
      · exact hxLm'
      · exact (Finset.disjoint_left.mp hRL_disj_rmvs hxL hxRm).elim
      · exact hxLm
      · exact hxLm
      · exact hxLm
    · intro hxLm
      exact ⟨Or.inr hxLm, Or.inl (Or.inr hxLm)⟩
  · refine ⟨middlePart_B_eq_rightPart_transpose_A R, ?_⟩
    change (R.leftPart.V ∪ R.middlePart.V) ∩ R.rightPart.transpose.V = R.rmvs
    rw [hright_V]
    ext x
    simp only [leftPart, middlePart, leftVerts, middleVerts, Finset.mem_inter, Finset.mem_union,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨(hxL | hxLm) | ((⟨_, hnot⟩ | hxLm) | hxRm), hxR | hxRm'⟩
      · exact (Finset.disjoint_left.mp hdisj_LR hxL hxR).elim
      · exact hxRm'
      · exact (Finset.disjoint_left.mp hRR_disj_lmvs hxR hxLm).elim
      · exact hxRm'
      · exact (hnot (Or.inr hxR)).elim
      · exact hxRm'
      · exact (Finset.disjoint_left.mp hRR_disj_lmvs hxR hxLm).elim
      · exact hxRm'
      · exact hxRm
      · exact hxRm
    · intro hxRm
      exact ⟨Or.inr (Or.inr hxRm), Or.inr hxRm⟩

/-- **Uniqueness of canonical ribbon decomposition (`lem:shape-decomposition`,
`norm-bounds-and-factoring.tex:242-251`)**: if `R = L ∘ T ∘ R'ᵀ` is any properly composable
decomposition into a left ribbon `L`, a middle ribbon `T`, and a left ribbon `R'`, then
`L = R.leftPart`, `T = R.middlePart`, and `R' = R.rightPart`. -/
theorem ribbon_decomposition_unique {n : ℕ} {R L T R' : Ribbon n}
    (hL : L.IsLeft) (hT : T.IsMiddle) (hR' : R'.IsLeft)
    (hLT : L.ProperlyComposable T)
    (hLTR' : (Ribbon.comp L T hLT.1).ProperlyComposable R'.transpose)
    (hEq : Ribbon.comp (Ribbon.comp L T hLT.1) R'.transpose hLTR'.1 = R) :
    L = R.leftPart ∧ T = R.middlePart ∧ R' = R.rightPart := by
  classical
  subst hEq
  set R0 := Ribbon.comp (Ribbon.comp L T hLT.1) R'.transpose hLTR'.1
  have hLB_TA : L.B = T.A := hLT.1
  have hTB_R'B : T.B = R'.B := hLTR'.1
  have hR'V_inter : (L.V ∪ T.V) ∩ R'.V = R'.B := by
    have h := hLTR'.2
    simpa [hTB_R'B] using h
  have hLV_inter : L.V ∩ (T.V ∪ R'.V) = L.B := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxL, hxT | hxR'⟩
      · have : x ∈ L.V ∩ T.V := Finset.mem_inter.mpr ⟨hxL, hxT⟩
        rwa [hLT.2] at this
      · have hxR'B : x ∈ R'.B :=
          hR'V_inter ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hxL, hxR'⟩
        have hxT : x ∈ T.V := T.hB (hTB_R'B.symm ▸ hxR'B)
        have : x ∈ L.V ∩ T.V := Finset.mem_inter.mpr ⟨hxL, hxT⟩
        rwa [hLT.2] at this
    · intro hxLB
      exact ⟨L.hB hxLB, Or.inl (T.hA (hLB_TA ▸ hxLB))⟩
  have hL_adj : ∀ {u v : Fin n}, L.simpleGraph.Adj u v → R0.simpleGraph.Adj u v := by
    intro u v h
    rw [Ribbon.simpleGraph_adj] at h ⊢
    refine ⟨h.1, ?_⟩
    simp only [R0, Ribbon.comp_E, Multiset.mem_add]
    exact Or.inl (Or.inl h.2)
  have hT_adj : ∀ {u v : Fin n}, T.simpleGraph.Adj u v → R0.simpleGraph.Adj u v := by
    intro u v h
    rw [Ribbon.simpleGraph_adj] at h ⊢
    refine ⟨h.1, ?_⟩
    simp only [R0, Ribbon.comp_E, Multiset.mem_add]
    exact Or.inl (Or.inr h.2)
  have hR'_adj : ∀ {u v : Fin n}, R'.simpleGraph.Adj u v → R0.simpleGraph.Adj u v := by
    intro u v h
    rw [Ribbon.simpleGraph_adj] at h ⊢
    refine ⟨h.1, ?_⟩
    simp only [R0, Ribbon.comp_E,
      Ribbon.transpose_E, Multiset.mem_add]
    exact Or.inr h.2
  have hLB_sep : IsVertexSep R0.simpleGraph R0.A R0.B L.B := by
    have hwalk : ∀ {u v : Fin n} (w : R0.simpleGraph.Walk u v),
        u ∈ L.V → v ∈ T.V ∪ R'.V → ∃ x ∈ w.support, x ∈ L.B := by
      intro u v w
      induction w with
      | @nil u =>
        intro hu hv
        exact ⟨u, SimpleGraph.Walk.start_mem_support _, hLV_inter ▸ Finset.mem_inter.mpr ⟨hu, hv⟩⟩
      | @cons u y z huy w' ih =>
        intro hu hv
        by_cases huB : u ∈ L.B
        · exact ⟨u, SimpleGraph.Walk.start_mem_support _, huB⟩
        · have hu_not : u ∉ T.V ∪ R'.V := by
            intro huTR
            exact huB (hLV_inter ▸ Finset.mem_inter.mpr ⟨hu, huTR⟩)
          have huy_adj := Ribbon.simpleGraph_adj.mp huy
          have huyL : ⟨s(u, y), Sym2.mk_isDiag_iff.not.mpr huy_adj.1⟩ ∈ L.E := by
            have hmem := huy_adj.2
            simp only [R0, Ribbon.comp_E,
              Ribbon.transpose_E,
              Multiset.mem_add] at hmem
            rcases hmem with (hL' | hT') | hR''
            · exact hL'
            · exact (hu_not (Finset.mem_union_left _ (T.hE _ hT' u (Sym2.mem_mk_left u y)))).elim
            · exact (hu_not (Finset.mem_union_right _
                (R'.hE _ hR'' u (Sym2.mem_mk_left u y)))).elim
          have hyL : y ∈ L.V := L.hE _ huyL y (Sym2.mem_mk_right u y)
          obtain ⟨x, hx, hxB⟩ := ih hyL hv
          exact ⟨x, List.mem_cons_of_mem u hx, hxB⟩
    intro a ha b hb w
    exact hwalk w (L.hA ha) (Finset.mem_union_right _ (R'.hA hb))
  have hR'B_sep : IsVertexSep R0.simpleGraph R0.A R0.B R'.B := by
    have hwalk : ∀ {u v : Fin n} (w : R0.simpleGraph.Walk u v),
        u ∈ L.V ∪ T.V → v ∈ R'.V → ∃ x ∈ w.support, x ∈ R'.B := by
      intro u v w
      induction w with
      | @nil u =>
        intro hu hv
        exact ⟨u, SimpleGraph.Walk.start_mem_support _, hR'V_inter ▸ Finset.mem_inter.mpr ⟨hu, hv⟩⟩
      | @cons u y z huy w' ih =>
        intro hu hv
        by_cases huB : u ∈ R'.B
        · exact ⟨u, SimpleGraph.Walk.start_mem_support _, huB⟩
        · have hu_not : u ∉ R'.V := by
            intro huR'
            exact huB (hR'V_inter ▸ Finset.mem_inter.mpr ⟨hu, huR'⟩)
          have hyLT : y ∈ L.V ∪ T.V := by
            have hmem := (Ribbon.simpleGraph_adj.mp huy).2
            simp only [R0, Ribbon.comp_E,
              Ribbon.transpose_E,
              Multiset.mem_add] at hmem
            rcases hmem with (hL' | hT') | hR''
            · exact Finset.mem_union_left _ (L.hE _ hL' y (Sym2.mem_mk_right u y))
            · exact Finset.mem_union_right _ (T.hE _ hT' y (Sym2.mem_mk_right u y))
            · exact (hu_not (R'.hE _ hR'' u (Sym2.mem_mk_left u y))).elim
          obtain ⟨x, hx, hxB⟩ := ih hyLT hv
          exact ⟨x, List.mem_cons_of_mem u hx, hxB⟩
    intro a ha b hb w
    exact hwalk w (Finset.mem_union_left _ (L.hA ha)) (R'.hA hb)
  -- Show `L.B.card ≤ mvsCard R0.simpleGraph R0.A R0.B` by concatenating Menger paths of `L`, `T`,
  -- `R'`
  have hcard_L : mvsCard L.simpleGraph L.A L.B = L.B.card :=
    ((hL.2.1 L.B L.hB).mpr rfl).2.symm
  have hcard_T : mvsCard T.simpleGraph T.A T.B = L.B.card := by
    rw [← hT.1.1.2, hLB_TA]
  have hcard_TB : R'.B.card = L.B.card := by
    rw [← hTB_R'B, hT.2.1.2, mvsCard_comm, hcard_T]
  have hcard_R' : mvsCard R'.simpleGraph R'.B R'.A = L.B.card := by
    rw [mvsCard_comm, ← ((hR'.2.1 R'.B R'.hB).mpr rfl).2, hcard_TB]
  have hLB_le_mvs : L.B.card ≤ mvsCard R0.simpleGraph R0.A R0.B := by
    set k := L.B.card
    obtain ⟨a₁, b₁, P₁, ha₁, hb₁, _, _, hdisj₁⟩ := mvsCard_eq_menger L.simpleGraph L.A L.B
    obtain ⟨a₂, b₂, P₂, ha₂, hb₂, _, _, hdisj₂⟩ := mvsCard_eq_menger T.simpleGraph T.A T.B
    obtain ⟨a₃, b₃, P₃, ha₃, hb₃, _, _, hdisj₃⟩ := mvsCard_eq_menger R'.simpleGraph R'.B R'.A
    -- Re-index all three families onto `Fin k`
    let e₁ : Fin k ≃ Fin (mvsCard L.simpleGraph L.A L.B) := finCongr hcard_L.symm
    let e₂ : Fin k ≃ Fin (mvsCard T.simpleGraph T.A T.B) := finCongr hcard_T.symm
    let e₃ : Fin k ≃ Fin (mvsCard R'.simpleGraph R'.B R'.A) := finCongr hcard_R'.symm
    let b₁' : Fin k → Fin n := fun i ↦ b₁ (e₁ i)
    let a₂' : Fin k → Fin n := fun i ↦ a₂ (e₂ i)
    let b₂' : Fin k → Fin n := fun i ↦ b₂ (e₂ i)
    let a₃' : Fin k → Fin n := fun i ↦ a₃ (e₃ i)
    have hb₁'_inj : Function.Injective b₁' := by
      intro i j hij
      by_contra hne
      have hdis := hdisj₁ (e₁.injective.ne hne)
      have hj : b₁ (e₁ i) ∈ (P₁ (e₁ j)).support := by
        change b₁' i ∈ _; rw [hij]; exact (P₁ (e₁ j)).end_mem_support
      exact List.disjoint_left.mp hdis (P₁ (e₁ i)).end_mem_support hj
    have ha₂'_inj : Function.Injective a₂' := by
      intro i j hij
      by_contra hne
      have hdis := hdisj₂ (e₂.injective.ne hne)
      have hj : a₂ (e₂ i) ∈ (P₂ (e₂ j)).support := by
        change a₂' i ∈ _; rw [hij]; exact (P₂ (e₂ j)).start_mem_support
      exact List.disjoint_left.mp hdis (P₂ (e₂ i)).start_mem_support hj
    have hb₂'_inj : Function.Injective b₂' := by
      intro i j hij
      by_contra hne
      have hdis := hdisj₂ (e₂.injective.ne hne)
      have hj : b₂ (e₂ i) ∈ (P₂ (e₂ j)).support := by
        change b₂' i ∈ _; rw [hij]; exact (P₂ (e₂ j)).end_mem_support
      exact List.disjoint_left.mp hdis (P₂ (e₂ i)).end_mem_support hj
    have ha₃'_inj : Function.Injective a₃' := by
      intro i j hij
      by_contra hne
      have hdis := hdisj₃ (e₃.injective.ne hne)
      have hj : a₃ (e₃ i) ∈ (P₃ (e₃ j)).support := by
        change a₃' i ∈ _; rw [hij]; exact (P₃ (e₃ j)).start_mem_support
      exact List.disjoint_left.mp hdis (P₃ (e₃ i)).start_mem_support hj
    have hb₁'_surj : ∀ x ∈ L.B, ∃ i : Fin k, b₁' i = x := by
      have himg : Finset.univ.image b₁' = L.B := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact hb₁ (e₁ i)
        · rw [Finset.card_image_of_injective _ hb₁'_inj, Finset.card_fin]
      intro x hx
      rw [← himg] at hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, hi⟩
    have ha₂'_surj : ∀ x ∈ L.B, ∃ i : Fin k, a₂' i = x := by
      have himg : Finset.univ.image a₂' = L.B := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact hLB_TA ▸ ha₂ (e₂ i)
        · rw [Finset.card_image_of_injective _ ha₂'_inj, Finset.card_fin]
      intro x hx
      rw [← himg] at hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, hi⟩
    have ha₃'_surj : ∀ x ∈ R'.B, ∃ i : Fin k, a₃' i = x := by
      have himg : Finset.univ.image a₃' = R'.B := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact ha₃ (e₃ i)
        · rw [Finset.card_image_of_injective _ ha₃'_inj, Finset.card_fin, hcard_TB]
      intro x hx
      rw [← himg] at hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, hi⟩
    have hb₂'_surj : ∀ x ∈ R'.B, ∃ i : Fin k, b₂' i = x := by
      have himg : Finset.univ.image b₂' = R'.B := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact hTB_R'B ▸ hb₂ (e₂ i)
        · rw [Finset.card_image_of_injective _ hb₂'_inj, Finset.card_fin, hcard_TB]
      intro x hx
      rw [← himg] at hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, hi⟩
    let jOf : Fin k → Fin k := fun i ↦ Classical.choose (ha₂'_surj (b₁' i) (hb₁ (e₁ i)))
    have hjOf : ∀ i, a₂' (jOf i) = b₁' i := fun i ↦
      Classical.choose_spec (ha₂'_surj (b₁' i) (hb₁ (e₁ i)))
    let mOf : Fin k → Fin k := fun i ↦
      Classical.choose (ha₃'_surj (b₂' (jOf i)) (hTB_R'B ▸ hb₂ (e₂ (jOf i))))
    have hmOf : ∀ i, a₃' (mOf i) = b₂' (jOf i) := fun i ↦
      Classical.choose_spec (ha₃'_surj (b₂' (jOf i)) (hTB_R'B ▸ hb₂ (e₂ (jOf i))))
    let homL : L.simpleGraph →g R0.simpleGraph := ⟨id, fun h ↦ hL_adj h⟩
    let homT : T.simpleGraph →g R0.simpleGraph := ⟨id, fun h ↦ hT_adj h⟩
    let homR' : R'.simpleGraph →g R0.simpleGraph := ⟨id, fun h ↦ hR'_adj h⟩
    let W : ∀ i : Fin k, R0.simpleGraph.Walk (a₁ (e₁ i)) (b₃ (e₃ (mOf i))) := fun i ↦
      (((P₁ (e₁ i)).map homL).append
        (((P₂ (e₂ (jOf i))).map homT).copy (hjOf i) rfl)).append
        (((P₃ (e₃ (mOf i))).map homR').copy (hmOf i) rfl)
    have hW_mem : ∀ i v, v ∈ (W i).support →
        v ∈ (P₁ (e₁ i)).support ∨ v ∈ (P₂ (e₂ (jOf i))).support ∨
        v ∈ (P₃ (e₃ (mOf i))).support := by
      intro i v hv
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
      rcases hv with h12 | h3
      · rw [SimpleGraph.Walk.support_append, List.mem_append] at h12
        rcases h12 with h1' | h2'
        · left; simpa [homL, SimpleGraph.Walk.support_map] using h1'
        · right; left
          have h2'' := List.mem_of_mem_tail h2'
          simpa [homT, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] using h2''
      · right; right
        have h3' := List.mem_of_mem_tail h3
        simpa [homR', SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] using h3'
    have hP1_LB : ∀ i v, v ∈ (P₁ (e₁ i)).support → v ∈ L.B → v = b₁' i := by
      intro i v hv hvB
      obtain ⟨r, rfl⟩ := hb₁'_surj v hvB
      by_contra hne
      have hir : i ≠ r := fun h ↦ hne (congrArg b₁' h.symm)
      exact List.disjoint_left.mp (hdisj₁ (e₁.injective.ne hir)) hv (P₁ (e₁ r)).end_mem_support
    have hP2_LB : ∀ i v, v ∈ (P₂ (e₂ i)).support → v ∈ L.B → v = a₂' i := by
      intro i v hv hvB
      obtain ⟨r, rfl⟩ := ha₂'_surj v hvB
      by_contra hne
      have hir : i ≠ r := fun h ↦ hne (congrArg a₂' h.symm)
      exact List.disjoint_left.mp (hdisj₂ (e₂.injective.ne hir)) hv (P₂ (e₂ r)).start_mem_support
    have hP2_R'B : ∀ i v, v ∈ (P₂ (e₂ i)).support → v ∈ R'.B → v = b₂' i := by
      intro i v hv hvB
      obtain ⟨r, rfl⟩ := hb₂'_surj v hvB
      by_contra hne
      have hir : i ≠ r := fun h ↦ hne (congrArg b₂' h.symm)
      exact List.disjoint_left.mp (hdisj₂ (e₂.injective.ne hir)) hv (P₂ (e₂ r)).end_mem_support
    have hP3_R'B : ∀ i v, v ∈ (P₃ (e₃ i)).support → v ∈ R'.B → v = a₃' i := by
      intro i v hv hvB
      obtain ⟨r, rfl⟩ := ha₃'_surj v hvB
      by_contra hne
      have hir : i ≠ r := fun h ↦ hne (congrArg a₃' h.symm)
      exact List.disjoint_left.mp (hdisj₃ (e₃.injective.ne hir)) hv (P₃ (e₃ r)).start_mem_support
    have hW_disj : Pairwise fun i₁ i₂ : Fin k ↦ (W i₁).support.Disjoint (W i₂).support := by
      intro i₁ i₂ hne
      rw [List.disjoint_left]
      intro v hv₁ hv₂
      have hj_ne : jOf i₁ ≠ jOf i₂ := fun h ↦ hne (hb₁'_inj (by rw [← hjOf, ← hjOf, h]))
      have hm_ne : mOf i₁ ≠ mOf i₂ := fun h ↦ hj_ne (hb₂'_inj (by rw [← hmOf, ← hmOf, h]))
      have hV1 : ∀ i u, u ∈ (P₁ (e₁ i)).support → u ∈ L.V := fun i u hu ↦
        walk_mem_V L (L.hA (ha₁ (e₁ i))) (P₁ (e₁ i)) u hu
      have hV2 : ∀ i u, u ∈ (P₂ (e₂ i)).support → u ∈ T.V := fun i u hu ↦
        walk_mem_V T (T.hA (ha₂ (e₂ i))) (P₂ (e₂ i)) u hu
      have hV3 : ∀ i u, u ∈ (P₃ (e₃ i)).support → u ∈ R'.V := fun i u hu ↦
        walk_mem_V R' (R'.hB (ha₃ (e₃ i))) (P₃ (e₃ i)) u hu
      rcases hW_mem i₁ v hv₁ with h1₁ | h2₁ | h3₁ <;>
        rcases hW_mem i₂ v hv₂ with h1₂ | h2₂ | h3₂
      · exact List.disjoint_left.mp (hdisj₁ (e₁.injective.ne hne)) h1₁ h1₂
      · have hvB : v ∈ L.B := hLT.2 ▸ Finset.mem_inter.mpr ⟨hV1 _ _ h1₁, hV2 _ _ h2₂⟩
        exact hne (hb₁'_inj (by rw [← hP1_LB i₁ v h1₁ hvB, hP2_LB (jOf i₂) v h2₂ hvB, hjOf]))
      · have hvB : v ∈ L.B :=
          hLV_inter ▸ Finset.mem_inter.mpr ⟨hV1 _ _ h1₁, Finset.mem_union_right _ (hV3 _ _ h3₂)⟩
        have hvR'B : v ∈ R'.B :=
          hR'V_inter ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (hV1 _ _ h1₁), hV3 _ _ h3₂⟩
        have hEq3 : v = b₂' (jOf i₂) := (hP3_R'B (mOf i₂) v h3₂ hvR'B).trans (hmOf i₂)
        have hEq2 : v = a₂' (jOf i₂) :=
          hP2_LB (jOf i₂) v (hEq3 ▸ (P₂ (e₂ (jOf i₂))).end_mem_support) hvB
        exact hne (hb₁'_inj (by rw [← hP1_LB i₁ v h1₁ hvB, hEq2, hjOf]))
      · have hvB : v ∈ L.B := hLT.2 ▸ Finset.mem_inter.mpr ⟨hV1 _ _ h1₂, hV2 _ _ h2₁⟩
        exact hne (hb₁'_inj (by rw [← hP1_LB i₂ v h1₂ hvB, hP2_LB (jOf i₁) v h2₁ hvB, hjOf])).symm
      · exact List.disjoint_left.mp (hdisj₂ (e₂.injective.ne hj_ne)) h2₁ h2₂
      · have hvR'B : v ∈ R'.B :=
          hR'V_inter ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hV2 _ _ h2₁), hV3 _ _ h3₂⟩
        exact hj_ne (hb₂'_inj (by rw [← hP2_R'B (jOf i₁) v h2₁ hvR'B, hP3_R'B (mOf i₂) v h3₂ hvR'B,
          hmOf]))
      · have hvB : v ∈ L.B :=
          hLV_inter ▸ Finset.mem_inter.mpr ⟨hV1 _ _ h1₂, Finset.mem_union_right _ (hV3 _ _ h3₁)⟩
        have hvR'B : v ∈ R'.B :=
          hR'V_inter ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (hV1 _ _ h1₂), hV3 _ _ h3₁⟩
        have hEq3 : v = b₂' (jOf i₁) := (hP3_R'B (mOf i₁) v h3₁ hvR'B).trans (hmOf i₁)
        have hEq2 : v = a₂' (jOf i₁) :=
          hP2_LB (jOf i₁) v (hEq3 ▸ (P₂ (e₂ (jOf i₁))).end_mem_support) hvB
        exact hne (hb₁'_inj (by rw [← hP1_LB i₂ v h1₂ hvB, hEq2, hjOf])).symm
      · have hvR'B : v ∈ R'.B :=
          hR'V_inter ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hV2 _ _ h2₂), hV3 _ _ h3₁⟩
        exact hj_ne (hb₂'_inj (by rw [← hP2_R'B (jOf i₂) v h2₂ hvR'B, hP3_R'B (mOf i₁) v h3₁ hvR'B,
          hmOf])).symm
      · exact List.disjoint_left.mp (hdisj₃ (e₃.injective.ne hm_ne)) h3₁ h3₂
    obtain ⟨S, hSsep, hScard⟩ := exists_mvs R0.simpleGraph R0.A R0.B
    have hle := SimpleGraph.card_le_card_of_forall_exists_mem_support
      (fun i ↦ ha₁ (e₁ i)) (fun i ↦ hb₃ (e₃ (mOf i))) hW_disj hSsep
    simpa [hScard] using hle
  have hLB_mvs : IsMinVertexSep R0.simpleGraph R0.A R0.B L.B :=
    ⟨hLB_sep, (le_antisymm (mvsCard_le_card hLB_sep) hLB_le_mvs).symm⟩
  have hR'B_mvs : IsMinVertexSep R0.simpleGraph R0.B R0.A R'.B :=
    ⟨isVertexSep_comm.mp hR'B_sep, by rw [mvsCard_comm, hcard_TB, ← hLB_mvs.2]⟩
  -- Deduce `R0.lmvs = L.B` from uniqueness of MVS in `L`!
  have hlmvs_eq : R0.lmvs = L.B := by
    have hLmvs := isLeftmostMVS_lmvs R0.simpleGraph R0.A R0.B
    have hsepL : IsVertexSep L.simpleGraph L.A L.B (R0.lmvs ∩ L.V) := by
      intro a ha b hb w
      let wR : R0.simpleGraph.Walk a b := w.map ⟨id, fun h ↦ hL_adj h⟩
      obtain ⟨x, hx, hxL⟩ := hLmvs.2 L.B hLB_mvs a ha b hb wR
      have hxw : x ∈ w.support := by simpa [wR, SimpleGraph.Walk.support_map] using hx
      exact ⟨x, hxw, Finset.mem_inter.mpr ⟨hxL, walk_mem_V L (L.hA ha) w x hxw⟩⟩
    have hle1 : L.B.card ≤ (R0.lmvs ∩ L.V).card := hcard_L ▸ mvsCard_le_card hsepL
    have hle2 : (R0.lmvs ∩ L.V).card ≤ R0.lmvs.card := Finset.card_le_card Finset.inter_subset_left
    have hcard_eq : R0.lmvs.card = L.B.card := hLmvs.1.2.trans hLB_mvs.2.symm
    have hinter_eq : R0.lmvs ∩ L.V = R0.lmvs :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hsubV : R0.lmvs ⊆ L.V := by
      intro x hx; rw [← hinter_eq] at hx; exact (Finset.mem_inter.mp hx).2
    have hmvsL : IsMinVertexSep L.simpleGraph L.A L.B R0.lmvs :=
      ⟨hinter_eq ▸ hsepL, hcard_eq.trans hcard_L.symm⟩
    exact (hL.2.1 R0.lmvs hsubV).mp hmvsL
  -- Symmetrically deduce `R0.rmvs = R'.B` from uniqueness of MVS in `R'`!
  have hrmvs_eq : R0.rmvs = R'.B := by
    have hRmvs := isRightmostMVS_rmvs R0.simpleGraph R0.A R0.B
    have hsepR' : IsVertexSep R'.simpleGraph R'.A R'.B (R0.rmvs ∩ R'.V) := by
      intro a ha b hb w
      let wR : R0.simpleGraph.Walk a b := w.map ⟨id, fun h ↦ hR'_adj h⟩
      obtain ⟨x, hx, hxR⟩ := hRmvs.2 R'.B hR'B_mvs a ha b hb wR
      have hxw : x ∈ w.support := by simpa [wR, SimpleGraph.Walk.support_map] using hx
      exact ⟨x, hxw, Finset.mem_inter.mpr ⟨hxR, walk_mem_V R' (R'.hA ha) w x hxw⟩⟩
    have hcard_R'A : mvsCard R'.simpleGraph R'.A R'.B = R'.B.card :=
      ((hR'.2.1 R'.B R'.hB).mpr rfl).2.symm
    have hle1 : R'.B.card ≤ (R0.rmvs ∩ R'.V).card := hcard_R'A ▸ mvsCard_le_card hsepR'
    have hle2 : (R0.rmvs ∩ R'.V).card ≤ R0.rmvs.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hcard_eq : R0.rmvs.card = R'.B.card := hRmvs.1.2.trans hR'B_mvs.2.symm
    have hinter_eq : R0.rmvs ∩ R'.V = R0.rmvs :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hsubV : R0.rmvs ⊆ R'.V := by
      intro x hx; rw [← hinter_eq] at hx; exact (Finset.mem_inter.mp hx).2
    have hmvsR' : IsMinVertexSep R'.simpleGraph R'.A R'.B R0.rmvs :=
      ⟨hinter_eq ▸ hsepR', hcard_eq.trans hcard_R'A.symm⟩
    exact (hR'.2.1 R0.rmvs hsubV).mp hmvsR'
  -- Deduce `RL = L.V \ L.B` and `RR = R'.V \ R'.B`
  have hRL_eq : reachableAvoiding R0.simpleGraph R0.A R0.lmvs = L.V \ L.B := by
    rw [hlmvs_eq]
    ext x
    simp only [mem_reachableAvoiding, Finset.mem_sdiff]
    constructor
    · rintro ⟨a, ha, w, hw⟩
      have hstay : ∀ {u v : Fin n} (p : R0.simpleGraph.Walk u v),
          u ∈ L.V → (∀ z ∈ p.support, z ∉ L.B) → v ∈ L.V := by
        intro u v p
        induction p with
        | nil => intro hu _; exact hu
        | @cons u y z huy p' ih =>
          intro hu hp
          have huB : u ∉ L.B := hp u (SimpleGraph.Walk.start_mem_support _)
          have hu_not : u ∉ T.V ∪ R'.V := fun huTR ↦
            huB (hLV_inter ▸ Finset.mem_inter.mpr ⟨hu, huTR⟩)
          have huy_adj := Ribbon.simpleGraph_adj.mp huy
          have huyL : ⟨s(u, y), Sym2.mk_isDiag_iff.not.mpr huy_adj.1⟩ ∈ L.E := by
            have hmem := huy_adj.2
            simp only [R0, Ribbon.comp_E,
              Ribbon.transpose_E,
              Multiset.mem_add] at hmem
            rcases hmem with (hL' | hT') | hR''
            · exact hL'
            · exact (hu_not (Finset.mem_union_left _ (T.hE _ hT' u (Sym2.mem_mk_left u y)))).elim
            · exact (hu_not (Finset.mem_union_right _
                (R'.hE _ hR'' u (Sym2.mem_mk_left u y)))).elim
          exact ih (L.hE _ huyL y (Sym2.mem_mk_right u y))
            (fun t ht ↦ hp t (List.mem_cons_of_mem u ht))
      exact ⟨hstay w (L.hA ha) hw, hw x w.end_mem_support⟩
    · rintro ⟨hxL, hxnotB⟩
      obtain ⟨a, ha, w, hw⟩ := mem_reachableAvoiding.mp (hL.2.2.2 x hxL hxnotB)
      refine ⟨a, ha, w.map ⟨id, fun h ↦ hL_adj h⟩, fun z hz ↦ ?_⟩
      exact hw z (by simpa [SimpleGraph.Walk.support_map] using hz)
  have hRR_eq : reachableAvoiding R0.simpleGraph R0.B R0.rmvs = R'.V \ R'.B := by
    rw [hrmvs_eq]
    ext x
    simp only [mem_reachableAvoiding, Finset.mem_sdiff]
    constructor
    · rintro ⟨b, hb, w, hw⟩
      have hstay : ∀ {u v : Fin n} (p : R0.simpleGraph.Walk u v),
          u ∈ R'.V → (∀ z ∈ p.support, z ∉ R'.B) → v ∈ R'.V := by
        intro u v p
        induction p with
        | nil => intro hu _; exact hu
        | @cons u y z huy p' ih =>
          intro hu hp
          have huB : u ∉ R'.B := hp u (SimpleGraph.Walk.start_mem_support _)
          have hu_not : u ∉ L.V ∪ T.V := fun huLT ↦
            huB (hR'V_inter ▸ Finset.mem_inter.mpr ⟨huLT, hu⟩)
          have huy_adj := Ribbon.simpleGraph_adj.mp huy
          have huyR' : ⟨s(u, y), Sym2.mk_isDiag_iff.not.mpr huy_adj.1⟩ ∈ R'.E := by
            have hmem := huy_adj.2
            simp only [R0, Ribbon.comp_E,
              Ribbon.transpose_E,
              Multiset.mem_add] at hmem
            rcases hmem with (hL' | hT') | hR''
            · exact (hu_not (Finset.mem_union_left _ (L.hE _ hL' u (Sym2.mem_mk_left u y)))).elim
            · exact (hu_not (Finset.mem_union_right _
                (T.hE _ hT' u (Sym2.mem_mk_left u y)))).elim
            · exact hR''
          exact ih (R'.hE _ huyR' y (Sym2.mem_mk_right u y))
            (fun t ht ↦ hp t (List.mem_cons_of_mem u ht))
      exact ⟨hstay w (R'.hA hb) hw, hw x w.end_mem_support⟩
    · rintro ⟨hxR', hxnotB⟩
      obtain ⟨b, hb, w, hw⟩ := mem_reachableAvoiding.mp (hR'.2.2.2 x hxR' hxnotB)
      refine ⟨b, hb, w.map ⟨id, fun h ↦ hR'_adj h⟩, fun z hz ↦ ?_⟩
      exact hw z (by simpa [SimpleGraph.Walk.support_map] using hz)
  -- Vertex set equalities
  have hLV_eq : L.V = R0.leftPart.V := by
    change L.V = reachableAvoiding R0.simpleGraph R0.A R0.lmvs ∪ R0.lmvs
    rw [hRL_eq, hlmvs_eq]
    exact (Finset.sdiff_union_of_subset L.hB).symm
  have hR'V_eq : R'.V = R0.rightPart.V := by
    have h1 : R0.rightPart.V = reachableAvoiding R0.simpleGraph R0.B R0.rmvs ∪ R0.rmvs := by
      simp only [rightPart, leftPart, leftVerts, transpose_simpleGraph, transpose_lmvs]
      rfl
    rw [h1, hRR_eq, hrmvs_eq]
    exact (Finset.sdiff_union_of_subset R'.hB).symm
  have hTV_eq : T.V = R0.middlePart.V := by
    change T.V =
      (R0.V \ (reachableAvoiding R0.simpleGraph R0.A R0.lmvs ∪
        reachableAvoiding R0.simpleGraph R0.B R0.rmvs)) ∪ R0.lmvs ∪ R0.rmvs
    rw [hRL_eq, hRR_eq, hlmvs_eq, hrmvs_eq]
    ext x
    simp only [R0, Ribbon.comp_V, Ribbon.transpose_V,
      Finset.mem_union,
      Finset.mem_sdiff]
    constructor
    · intro hxT
      have hnotL : ¬ (x ∈ L.V ∧ x ∉ L.B) := fun ⟨hxL, hnot⟩ ↦
        hnot (hLT.2 ▸ Finset.mem_inter.mpr ⟨hxL, hxT⟩)
      have hnotR' : ¬ (x ∈ R'.V ∧ x ∉ R'.B) := fun ⟨hxR', hnot⟩ ↦
        hnot (hR'V_inter ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxT, hxR'⟩)
      exact Or.inl (Or.inl ⟨Or.inl (Or.inr hxT), fun h ↦ h.elim hnotL hnotR'⟩)
    · rintro ((⟨(hxL | hxT) | hxR', hnot⟩ | hxLB) | hxR'B)
      · by_cases hxB : x ∈ L.B
        · exact T.hA (hLB_TA ▸ hxB)
        · exact (hnot (Or.inl ⟨hxL, hxB⟩)).elim
      · exact hxT
      · by_cases hxB : x ∈ R'.B
        · exact T.hB (hTB_R'B.symm ▸ hxB)
        · exact (hnot (Or.inr ⟨hxR', hxB⟩)).elim
      · exact T.hA (hLB_TA ▸ hxLB)
      · exact T.hB (hTB_R'B.symm ▸ hxR'B)
  -- Edge multiset equalities
  have hLE_pred : ∀ e ∈ L.E, ∃ x ∈ e.1, x ∈ L.V \ L.B := fun e he ↦ by
    by_contra hall; push Not at hall
    exact hL.2.2.1 e he fun x hx ↦
      by_contra fun hxnotB ↦ hall x hx (Finset.mem_sdiff.mpr ⟨L.hE e he x hx, hxnotB⟩)
  have hR'E_pred : ∀ e ∈ R'.E, ∃ x ∈ e.1, x ∈ R'.V \ R'.B := fun e he ↦ by
    by_contra hall; push Not at hall
    exact hR'.2.2.1 e he fun x hx ↦
      by_contra fun hxnotB ↦ hall x hx (Finset.mem_sdiff.mpr ⟨R'.hE e he x hx, hxnotB⟩)
  have hTE_pred : ∀ e ∈ T.E, ∀ x ∈ e.1, x ∉ L.V \ L.B ∧ x ∉ R'.V \ R'.B := fun e he x hx ↦ by
    have hxT := T.hE e he x hx
    refine ⟨fun hxL ↦ ?_, fun hxR' ↦ ?_⟩
    · rw [Finset.mem_sdiff] at hxL
      exact hxL.2 (hLT.2 ▸ Finset.mem_inter.mpr ⟨hxL.1, hxT⟩)
    · rw [Finset.mem_sdiff] at hxR'
      exact hxR'.2 (hR'V_inter ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxT, hxR'.1⟩)
  have hL_not_RR : ∀ e ∈ L.E, ∀ x ∈ e.1, x ∉ R'.V \ R'.B := fun e he x hx hxR' ↦ by
    rw [Finset.mem_sdiff] at hxR'
    exact hxR'.2 (hR'V_inter ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (L.hE e he x hx),
      hxR'.1⟩)
  have hR'_not_RL : ∀ e ∈ R'.E, ∀ x ∈ e.1, x ∉ L.V \ L.B := fun e he x hx hxL ↦ by
    rw [Finset.mem_sdiff] at hxL
    exact hxL.2 (hLV_inter ▸ Finset.mem_inter.mpr ⟨hxL.1,
      Finset.mem_union_right _ (R'.hE e he x hx)⟩)
  have hLE_eq : L.E = R0.leftPart.E := by
    change L.E = R0.E.filter fun e ↦ ∃ x ∈ e.1, x ∈ reachableAvoiding R0.simpleGraph R0.A R0.lmvs
    rw [hRL_eq]
    ext e
    simp only [R0, Ribbon.comp_E, Ribbon.transpose_E, Multiset.count_filter, Multiset.count_add]
    by_cases hP : ∃ x ∈ e.1, x ∈ L.V \ L.B
    · simp only [hP, ↓reduceIte]
      have hcT : Multiset.count e T.E = 0 := Multiset.count_eq_zero.mpr fun heT ↦
        let ⟨x, hx, hxL⟩ := hP; (hTE_pred e heT x hx).1 hxL
      have hcR' : Multiset.count e R'.E = 0 := Multiset.count_eq_zero.mpr fun heR' ↦
        let ⟨x, hx, hxL⟩ := hP; hR'_not_RL e heR' x hx hxL
      omega
    · simp only [hP, ↓reduceIte]
      exact Multiset.count_eq_zero.mpr fun heL ↦ hP (hLE_pred e heL)
  have hR'E_eq : R'.E = R0.rightPart.E := by
    have h1 : R0.rightPart.E =
        R0.E.filter fun e ↦ ∃ x ∈ e.1, x ∈ reachableAvoiding R0.simpleGraph R0.B R0.rmvs := by
      simp only [rightPart, leftPart, transpose_simpleGraph, transpose_lmvs]
      rfl
    rw [h1, hRR_eq]
    ext e
    simp only [R0, Ribbon.comp_E, Ribbon.transpose_E, Multiset.count_filter, Multiset.count_add]
    by_cases hP : ∃ x ∈ e.1, x ∈ R'.V \ R'.B
    · simp only [hP, ↓reduceIte]
      have hcL : Multiset.count e L.E = 0 := Multiset.count_eq_zero.mpr fun heL ↦
        let ⟨x, hx, hxR'⟩ := hP; hL_not_RR e heL x hx hxR'
      have hcT : Multiset.count e T.E = 0 := Multiset.count_eq_zero.mpr fun heT ↦
        let ⟨x, hx, hxR'⟩ := hP; (hTE_pred e heT x hx).2 hxR'
      omega
    · simp only [hP, ↓reduceIte]
      exact Multiset.count_eq_zero.mpr fun heR' ↦ hP (hR'E_pred e heR')
  have hTE_eq : T.E = R0.middlePart.E := by
    change T.E = R0.E.filter fun e ↦ ∀ x ∈ e.1,
      x ∉ reachableAvoiding R0.simpleGraph R0.A R0.lmvs ∧
      x ∉ reachableAvoiding R0.simpleGraph R0.B R0.rmvs
    rw [hRL_eq, hRR_eq]
    ext e
    simp only [R0, Ribbon.comp_E, Ribbon.transpose_E, Multiset.count_filter, Multiset.count_add]
    by_cases hP : ∀ x ∈ e.1, x ∉ L.V \ L.B ∧ x ∉ R'.V \ R'.B
    · rw [ite_eq_left hP]
      have hcL : Multiset.count e L.E = 0 := Multiset.count_eq_zero.mpr fun heL ↦
        let ⟨x, hx, hxL⟩ := hLE_pred e heL; (hP x hx).1 hxL
      have hcR' : Multiset.count e R'.E = 0 := Multiset.count_eq_zero.mpr fun heR' ↦
        let ⟨x, hx, hxR'⟩ := hR'E_pred e heR'; (hP x hx).2 hxR'
      omega
    · rw [ite_eq_right hP]
      exact Multiset.count_eq_zero.mpr fun heT ↦ hP (hTE_pred e heT)
  have hR0_rightB : R0.rightPart.B = R'.B :=
    (transpose_lmvs R0).trans hrmvs_eq
  exact ⟨Ribbon.ext hLV_eq hLE_eq rfl hlmvs_eq.symm,
    Ribbon.ext hTV_eq hTE_eq (hLB_TA.symm.trans hlmvs_eq.symm) (hTB_R'B.trans hrmvs_eq.symm),
    Ribbon.ext hR'V_eq hR'E_eq rfl hR0_rightB.symm⟩

end Ribbon

end Papers.arxiv_2111_09250
