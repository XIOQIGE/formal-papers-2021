module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl, "Convex
   $(0,1)$-Matrices and Their Epitopes", arXiv:2101.04148 (v1),
   https://arxiv.org/abs/2101.04148. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04148.Defs
public import Papers.arxiv_2101_04148.Reconstruction
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.IntervalCases

/-!
# Directed Convex Matrices, Polyominoes, and Ferrers Diagrams

Formalizes Section 2 (lines 238–344) of Brualdi and Dahl, *Convex $(0,1)$-Matrices and Their
Epitopes* (`arXiv:2101.04148v1`), under standard Lean axioms: bipartite graph connectivity
characterization, directional source uniqueness and corner characterizations, Theorem
`\ref{lem:balazs}` (uniqueness and $O(mn)$ reconstruction), Example `\ref{ex:source}`,
`IsFerrersArray` (bridged to `Matrix.ferrersMatrix`), Theorem `\ref{lem:epi}`, and Corollaries
`\ref{cor:new}` and `\ref{cor:new2}`.

## Source correspondence & formalization notes

Formalization notes: None.
-/

public section

namespace Papers.arxiv_2101_04148

open Finset
open scoped Matrix

variable {m n : ℕ}

/-! ### 0. Bipartite graph connectivity characterization -/

/-- The bipartite graph on `Fin m ⊕ Fin n` whose biadjacency matrix is `A`: `.inl i` and `.inr j`
are adjacent iff `A i j = 1`. -/
@[expose] def biadjSimpleGraph (A : Matrix (Fin m) (Fin n) ℕ) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj u v := match u, v with
    | .inl i, .inr j => A i j = 1
    | .inr j, .inl i => A i j = 1
    | _, _ => False
  symm := ⟨fun u v huv ↦ by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u hu ↦ by cases u <;> simp_all⟩

lemma biadjSimpleGraph_def (A : Matrix (Fin m) (Fin n) ℕ) :
    biadjSimpleGraph A =
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inr j => A i j = 1
          | .inr j, .inl i => A i j = 1
          | _, _ => False
        symm := ⟨fun u v huv ↦ by cases u <;> cases v <;> simp_all⟩
        loopless := ⟨fun u hu ↦ by cases u <;> simp_all⟩ } := rfl

@[simp, grind =] lemma biadjSimpleGraph_adj_inl_inr (A : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) :
    (biadjSimpleGraph A).Adj (.inl i) (.inr j) ↔ A i j = 1 := Iff.rfl

@[simp, grind =] lemma biadjSimpleGraph_adj_inr_inl (A : Matrix (Fin m) (Fin n) ℕ)
    (j : Fin n) (i : Fin m) :
    (biadjSimpleGraph A).Adj (.inr j) (.inl i) ↔ A i j = 1 := Iff.rfl

@[simp, grind =] lemma biadjSimpleGraph_adj_inl_inl (A : Matrix (Fin m) (Fin n) ℕ)
    (i₁ i₂ : Fin m) :
    (biadjSimpleGraph A).Adj (.inl i₁) (.inl i₂) ↔ False := Iff.rfl

@[simp, grind =] lemma biadjSimpleGraph_adj_inr_inr (A : Matrix (Fin m) (Fin n) ℕ)
    (j₁ j₂ : Fin n) :
    (biadjSimpleGraph A).Adj (.inr j₁) (.inr j₂) ↔ False := Iff.rfl

/-- `biadjSimpleGraph A` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem biadjSimpleGraph_isBipartiteWith (A : Matrix (Fin m) (Fin n) ℕ) :
    (biadjSimpleGraph A).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
    cases hj
  mem_of_adj u v huv := by
    cases u with
    | inl i =>
      cases v with
      | inl _ => exact absurd huv (biadjSimpleGraph_adj_inl_inl A _ _).mp
      | inr j => exact Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    | inr j =>
      cases v with
      | inl i => exact Or.inr ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
      | inr _ => exact absurd huv (biadjSimpleGraph_adj_inr_inr A _ _).mp

/-- Two positions `p, q : Fin m × Fin n` are *same-line rookwise adjacent* in `A` if both hold
`1` and they share a row or column. -/
def sameLineRookAdj (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) : Prop :=
  A p.1 p.2 = 1 ∧ A q.1 q.2 = 1 ∧ (p.1 = q.1 ∨ p.2 = q.2)

lemma sameLineRookAdj_def (A : Matrix (Fin m) (Fin n) ℕ) (p q : Fin m × Fin n) :
    sameLineRookAdj A p q ↔ A p.1 p.2 = 1 ∧ A q.1 q.2 = 1 ∧ (p.1 = q.1 ∨ p.2 = q.2) := Iff.rfl

/-- Same-line rookwise adjacency is symmetric. -/
lemma sameLineRookAdj_symm {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : sameLineRookAdj A p q) : sameLineRookAdj A q p :=
  ⟨h.2.1, h.1, h.2.2.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)⟩

/-- Every Manhattan-1 rookwise step is a same-line rookwise step. -/
lemma rookAdj_imp_sameLineRookAdj {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : rookAdj A p q) : sameLineRookAdj A p q :=
  ⟨h.1, h.2.1, h.2.2.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1)⟩

private lemma rookAdj_symm_path_aux {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : Relation.ReflTransGen (rookAdj A) p q) : Relation.ReflTransGen (rookAdj A) q p :=
  h.rec Relation.ReflTransGen.refl fun _ hs ih ↦ Relation.ReflTransGen.head (rookAdj_symm hs) ih

private def biadjCovers (A : Matrix (Fin m) (Fin n) ℕ) (u : Fin m ⊕ Fin n)
    (p : Fin m × Fin n) : Prop :=
  A p.1 p.2 = 1 ∧ match u with | .inl i => p.1 = i | .inr j => p.2 = j

private lemma sameLineRookAdj_of_biadjCovers {A : Matrix (Fin m) (Fin n) ℕ}
    {u : Fin m ⊕ Fin n} {p q : Fin m × Fin n}
    (hp : biadjCovers A u p) (hq : biadjCovers A u q) : sameLineRookAdj A p q := by
  refine ⟨hp.1, hq.1, ?_⟩
  cases u with
  | inl i => exact Or.inl (hp.2.trans hq.2.symm)
  | inr j => exact Or.inr (hp.2.trans hq.2.symm)

private lemma walk_imp_sameLineRook {A : Matrix (Fin m) (Fin n) ℕ}
    {u v : Fin m ⊕ Fin n} (w : (biadjSimpleGraph A).Walk u v) {p q : Fin m × Fin n}
    (hp : biadjCovers A u p) (hq : biadjCovers A v q) :
    Relation.ReflTransGen (sameLineRookAdj A) p q := by
  induction w generalizing p with
  | nil => exact Relation.ReflTransGen.single (sameLineRookAdj_of_biadjCovers hp hq)
  | @cons u x v hadj _ ih =>
    cases u with
    | inl i =>
      cases x with
      | inl _ => exact absurd hadj (biadjSimpleGraph_adj_inl_inl A _ _).mp
      | inr j =>
        have h1 : A i j = 1 := (biadjSimpleGraph_adj_inl_inr A i j).mp hadj
        exact Relation.ReflTransGen.head
          (sameLineRookAdj_of_biadjCovers hp (q := (i, j)) ⟨h1, rfl⟩)
          (ih (p := (i, j)) ⟨h1, rfl⟩ hq)
    | inr j =>
      cases x with
      | inl i =>
        have h1 : A i j = 1 := (biadjSimpleGraph_adj_inr_inl A j i).mp hadj
        exact Relation.ReflTransGen.head
          (sameLineRookAdj_of_biadjCovers hp (q := (i, j)) ⟨h1, rfl⟩)
          (ih (p := (i, j)) ⟨h1, rfl⟩ hq)
      | inr _ => exact absurd hadj (biadjSimpleGraph_adj_inr_inr A _ _).mp

/-- For a `(0, 1)`-matrix `A` with `0 < m`, `0 < n`, and no zero lines, `biadjSimpleGraph A` is
connected iff all `1`-entries of `A` are reachable under `sameLineRookAdj A`. -/
theorem biadjSimpleGraph_connected_iff_sameLineRook {A : Matrix (Fin m) (Fin n) ℕ}
    (hzo : A.IsZeroOneValued) (hm : 0 < m) (hn : 0 < n) (hno : HasNoZeroLines A) :
    (biadjSimpleGraph A).Connected ↔
      ∀ p q : Fin m × Fin n, A p.1 p.2 = 1 → A q.1 q.2 = 1 →
        Relation.ReflTransGen (sameLineRookAdj A) p q := by
  constructor
  · intro hconn p q hp hq
    obtain ⟨w⟩ := hconn (.inl p.1) (.inl q.1)
    exact walk_imp_sameLineRook w ⟨hp, rfl⟩ ⟨hq, rfl⟩
  · intro hreach
    have : Nonempty (Fin m ⊕ Fin n) := ⟨.inl ⟨0, hm⟩⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hvert : ∀ u : Fin m ⊕ Fin n,
        ∃ p : Fin m × Fin n, A p.1 p.2 = 1 ∧ (biadjSimpleGraph A).Reachable u (.inl p.1) := by
      intro u
      cases u with
      | inl i =>
        have hrow : 0 < A.rowSum i := hno.1 i
        rw [rowSum_eq_card_filter hzo, Finset.card_pos] at hrow
        obtain ⟨j, hj⟩ := hrow
        simp only [mem_filter, mem_univ, true_and] at hj
        exact ⟨(i, j), hj, SimpleGraph.Reachable.refl _⟩
      | inr j =>
        have hcol : 0 < A.colSum j := hno.2 j
        rw [colSum_eq_card_filter hzo, Finset.card_pos] at hcol
        obtain ⟨i, hi⟩ := hcol
        simp only [mem_filter, mem_univ, true_and] at hi
        exact ⟨(i, j), hi,
          SimpleGraph.Adj.reachable ((biadjSimpleGraph_adj_inr_inl A j i).mpr hi)⟩
    have hpair : ∀ {p q : Fin m × Fin n}, Relation.ReflTransGen (sameLineRookAdj A) p q →
        (biadjSimpleGraph A).Reachable (.inl p.1) (.inl q.1) := by
      intro p q hpq
      induction hpq with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail b c _ hbc ih =>
        rcases hbc.2.2 with hrow | hcol
        · exact hrow ▸ ih
        · have hadj1 : (biadjSimpleGraph A).Adj (.inl b.1) (.inr b.2) :=
            (biadjSimpleGraph_adj_inl_inr A b.1 b.2).mpr hbc.1
          have hadj2 : (biadjSimpleGraph A).Adj (.inr b.2) (.inl c.1) :=
            (biadjSimpleGraph_adj_inr_inl A b.2 c.1).mpr (hcol ▸ hbc.2.1)
          exact ih.trans (hadj1.reachable.trans hadj2.reachable)
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p, hp, hup⟩ := hvert u
    obtain ⟨q, hq, hvq⟩ := hvert v
    exact hup.trans ((hpair (hreach p q hp hq)).trans hvq.symm)

/-- When `0 < m` and `0 < n`, connectivity of `biadjSimpleGraph A` implies `HasNoZeroLines A`. -/
theorem hasNoZeroLines_of_biadjSimpleGraph_connected {A : Matrix (Fin m) (Fin n) ℕ}
    (hm : 0 < m) (hn : 0 < n) (hconn : (biadjSimpleGraph A).Connected) :
    HasNoZeroLines A := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨w⟩ := hconn (.inl i) (.inr ⟨0, hn⟩)
    cases w with
    | @cons _ v _ hadj _ =>
      cases v with
      | inl _ => exact absurd hadj (biadjSimpleGraph_adj_inl_inl A _ _).mp
      | inr j =>
        have h1 : A i j = 1 := (biadjSimpleGraph_adj_inl_inr A i j).mp hadj
        have hle : A i j ≤ A.rowSum i := by
          rw [Matrix.rowSum_apply]
          exact Finset.single_le_sum (f := fun j' ↦ A i j')
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
  · obtain ⟨w⟩ := hconn (.inr j) (.inl ⟨0, hm⟩)
    cases w with
    | @cons _ v _ hadj _ =>
      cases v with
      | inl i =>
        have h1 : A i j = 1 := (biadjSimpleGraph_adj_inr_inl A j i).mp hadj
        have hle : A i j ≤ A.colSum j := by
          rw [Matrix.colSum_apply]
          exact Finset.single_le_sum (f := fun i' ↦ A i' j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      | inr _ => exact absurd hadj (biadjSimpleGraph_adj_inr_inr A _ _).mp

private lemma rookAdj_path_row_le {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsRowConvex A)
    (i : Fin m) {j₁ j₂ : Fin n} (hle : j₁ ≤ j₂) (h1 : A i j₁ = 1) (h2 : A i j₂ = 1) :
    Relation.ReflTransGen (rookAdj A) (i, j₁) (i, j₂) := by
  suffices ∀ k : ℕ, ∀ a : Fin n, a ≤ j₂ → j₂.1 - a.1 = k → A i a = 1 →
      Relation.ReflTransGen (rookAdj A) (i, a) (i, j₂) from
    this (j₂.1 - j₁.1) j₁ hle rfl h1
  intro k
  induction k with
  | zero =>
    intro a ha hk _
    have heq : a = j₂ := Fin.ext (by have := Fin.le_def.mp ha; omega)
    rw [heq]
  | succ k ih =>
    intro a ha hk ha1
    have halt : a.1 < j₂.1 := by have := Fin.le_def.mp ha; omega
    let a' : Fin n := ⟨a.1 + 1, lt_of_le_of_lt halt j₂.isLt⟩
    have haa' : a ≤ a' := Fin.le_def.mpr (Nat.le_succ _)
    have ha'j : a' ≤ j₂ := Fin.le_def.mpr halt
    have ha'1 : A i a' = 1 := hA.eq_one_of_le_of_le i haa' ha'j ha1 h2
    have hstep : rookAdj A (i, a) (i, a') := ⟨ha1, ha'1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    exact Relation.ReflTransGen.head hstep (ih a' ha'j (by dsimp [a']; omega) ha'1)

private lemma rookAdj_path_row {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsRowConvex A)
    (i : Fin m) {j₁ j₂ : Fin n} (h1 : A i j₁ = 1) (h2 : A i j₂ = 1) :
    Relation.ReflTransGen (rookAdj A) (i, j₁) (i, j₂) := by
  rcases le_total j₁ j₂ with hle | hle
  · exact rookAdj_path_row_le hA i hle h1 h2
  · exact rookAdj_symm_path_aux (rookAdj_path_row_le hA i hle h2 h1)

private lemma rookAdj_path_col_le {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsColConvex A)
    (j : Fin n) {i₁ i₂ : Fin m} (hle : i₁ ≤ i₂) (h1 : A i₁ j = 1) (h2 : A i₂ j = 1) :
    Relation.ReflTransGen (rookAdj A) (i₁, j) (i₂, j) := by
  suffices ∀ k : ℕ, ∀ a : Fin m, a ≤ i₂ → i₂.1 - a.1 = k → A a j = 1 →
      Relation.ReflTransGen (rookAdj A) (a, j) (i₂, j) from
    this (i₂.1 - i₁.1) i₁ hle rfl h1
  intro k
  induction k with
  | zero =>
    intro a ha hk _
    have heq : a = i₂ := Fin.ext (by have := Fin.le_def.mp ha; omega)
    rw [heq]
  | succ k ih =>
    intro a ha hk ha1
    have halt : a.1 < i₂.1 := by have := Fin.le_def.mp ha; omega
    let a' : Fin m := ⟨a.1 + 1, lt_of_le_of_lt halt i₂.isLt⟩
    have haa' : a ≤ a' := Fin.le_def.mpr (Nat.le_succ _)
    have ha'i : a' ≤ i₂ := Fin.le_def.mpr halt
    have ha'1 : A a' j = 1 := hA.eq_one_of_le_of_le j haa' ha'i ha1 h2
    have hstep : rookAdj A (a, j) (a', j) := ⟨ha1, ha'1, Or.inr ⟨rfl, Or.inl rfl⟩⟩
    exact Relation.ReflTransGen.head hstep (ih a' ha'i (by dsimp [a']; omega) ha'1)

private lemma rookAdj_path_col {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsColConvex A)
    (j : Fin n) {i₁ i₂ : Fin m} (h1 : A i₁ j = 1) (h2 : A i₂ j = 1) :
    Relation.ReflTransGen (rookAdj A) (i₁, j) (i₂, j) := by
  rcases le_total i₁ i₂ with hle | hle
  · exact rookAdj_path_col_le hA j hle h1 h2
  · exact rookAdj_symm_path_aux (rookAdj_path_col_le hA j hle h2 h1)

/-- Under convexity (with `0 < m` and `0 < n`), rookwise connectivity is equivalent to
connectivity of the bipartite graph `biadjSimpleGraph A`. -/
theorem IsConvex.isRookConnected_iff_biadjSimpleGraph_connected
    {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A) (hm : 0 < m) (hn : 0 < n) :
    IsRookConnected A ↔ (biadjSimpleGraph A).Connected := by
  constructor
  · rintro ⟨hzo, hno, hconn⟩
    refine (biadjSimpleGraph_connected_iff_sameLineRook hzo hm hn hno).mpr fun p q hp hq ↦ ?_
    exact (hconn p q hp hq).rec Relation.ReflTransGen.refl
      fun _ hs ih ↦ ih.tail (rookAdj_imp_sameLineRookAdj hs)
  · intro hconn
    have hno := hasNoZeroLines_of_biadjSimpleGraph_connected hm hn hconn
    refine ⟨hA.isZeroOneValued, hno, fun p q hp hq ↦ ?_⟩
    have hsr :=
      (biadjSimpleGraph_connected_iff_sameLineRook hA.isZeroOneValued hm hn hno).mp hconn p q hp hq
    clear hq
    induction hsr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      refine ih.trans ?_
      rcases hstep.2.2 with hrow | hcol
      · have hbc := rookAdj_path_row hA.1 b.1 hstep.1 (hrow ▸ hstep.2.1)
        have hc_eq : (b.1, c.2) = c := Prod.ext hrow rfl
        rw [Prod.mk.eta, hc_eq] at hbc
        exact hbc
      · have hbc := rookAdj_path_col hA.2 b.2 hstep.1 (hcol ▸ hstep.2.1)
        have hc_eq : (c.1, b.2) = c := Prod.ext rfl hcol
        rw [Prod.mk.eta, hc_eq] at hbc
        exact hbc

/-- When `0 < m` and `0 < n`, `A` is a polyomino iff `A` is convex and `biadjSimpleGraph A` is
connected. -/
theorem isPolyomino_iff_isConvex_and_biadjSimpleGraph_connected
    {A : Matrix (Fin m) (Fin n) ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsPolyomino A ↔ IsConvex A ∧ (biadjSimpleGraph A).Connected := by
  rw [isPolyomino_iff]
  exact ⟨fun ⟨hc, hr⟩ ↦ ⟨hc, (hc.isRookConnected_iff_biadjSimpleGraph_connected hm hn).mp hr⟩,
    fun ⟨hc, hg⟩ ↦ ⟨hc, (hc.isRookConnected_iff_biadjSimpleGraph_connected hm hn).mpr hg⟩⟩

/-- Non-convex `(0, 1)`-matrix with no zero lines whose bipartite graph is connected even though
it is not rookwise connected (entry `(0, 2)` is isolated under Manhattan-1 `rookAdj`). -/
@[expose] def exNonConvexBipartiteConnected : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![1, 0, 1], ![1, 1, 0], ![0, 1, 1]]

lemma exNonConvexBipartiteConnected_def :
    exNonConvexBipartiteConnected = Matrix.of ![![1, 0, 1], ![1, 1, 0], ![0, 1, 1]] := rfl

/-- `exNonConvexBipartiteConnected` is not convex. -/
theorem exNonConvexBipartiteConnected_not_isConvex : ¬ IsConvex exNonConvexBipartiteConnected := by
  intro h
  have h1 : exNonConvexBipartiteConnected 0 1 = 1 :=
    h.row_eq_one_of_le_of_le 0 (j₁ := 0) (j₂ := 1) (j₃ := 2) (by decide) (by decide) rfl rfl
  exact absurd h1 (by decide)

/-- `exNonConvexBipartiteConnected` has a connected bipartite graph and no zero lines, yet is not
rookwise connected. -/
theorem exNonConvexBipartiteConnected_spec :
    (biadjSimpleGraph exNonConvexBipartiteConnected).Connected ∧
      HasNoZeroLines exNonConvexBipartiteConnected ∧
      ¬ IsRookConnected exNonConvexBipartiteConnected := by
  let M := exNonConvexBipartiteConnected
  have h00 : (biadjSimpleGraph M).Adj (.inl 0) (.inr 0) := by
    simp [M, exNonConvexBipartiteConnected]
  have h10 : (biadjSimpleGraph M).Adj (.inr 0) (.inl 1) := by
    simp [M, exNonConvexBipartiteConnected]
  have h11 : (biadjSimpleGraph M).Adj (.inl 1) (.inr 1) := by
    simp [M, exNonConvexBipartiteConnected]
  have h21 : (biadjSimpleGraph M).Adj (.inr 1) (.inl 2) := by
    simp [M, exNonConvexBipartiteConnected]
  have h22 : (biadjSimpleGraph M).Adj (.inl 2) (.inr 2) := by
    simp [M, exNonConvexBipartiteConnected]
  have hconn : (biadjSimpleGraph M).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨.inl 0, fun w ↦ ?_⟩
    rcases w with i | j
    · fin_cases i
      · exact SimpleGraph.Reachable.refl _
      · exact h00.reachable.trans h10.reachable
      · exact h00.reachable.trans (h10.reachable.trans (h11.reachable.trans h21.reachable))
    · fin_cases j
      · exact h00.reachable
      · exact h00.reachable.trans (h10.reachable.trans h11.reachable)
      · exact h00.reachable.trans
          (h10.reachable.trans (h11.reachable.trans (h21.reachable.trans h22.reachable)))
  have hno : HasNoZeroLines M :=
    ⟨fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide⟩
  refine ⟨hconn, hno, fun hrc ↦ ?_⟩
  rcases Relation.ReflTransGen.cases_head
      (hrc.2.2 (0, 2) (0, 0) rfl rfl) with hEq | ⟨⟨i, j⟩, hstep, _⟩
  · simp at hEq
  · fin_cases i <;> fin_cases j <;> simp [rookAdj_def, exNonConvexBipartiteConnected] at hstep

/-! ### 1. Directional sources and corner characterizations -/

private lemma exists_exit_of_rookPath {A : Matrix (Fin m) (Fin n) ℕ} (S : Fin m × Fin n → Prop)
    {a b : Fin m × Fin n} (hpath : Relation.ReflTransGen (rookAdj A) a b)
    (ha : S a) (hb : ¬ S b) : ∃ u v : Fin m × Fin n, rookAdj A u v ∧ S u ∧ ¬ S v := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd ha hb
  | @head x y hxy _ ih => exact (em (S y)).elim ih fun hny ↦ ⟨x, y, hxy, ha, hny⟩

/-- An SW-source of `A` is unique whenever it exists. -/
theorem IsSWSource.unique {A : Matrix (Fin m) (Fin n) ℕ} {s₁ s₂ : Fin m × Fin n}
    (h₁ : IsSWSource A s₁) (h₂ : IsSWSource A s₂) : s₁ = s₂ :=
  let h := Prod.mk.inj (IsSESource.unique h₁ h₂); Prod.ext h.1 (Fin.rev_inj.mp h.2)
/-- An NE-source of `A` is unique whenever it exists. -/
theorem IsNESource.unique {A : Matrix (Fin m) (Fin n) ℕ} {s₁ s₂ : Fin m × Fin n}
    (h₁ : IsNESource A s₁) (h₂ : IsNESource A s₂) : s₁ = s₂ :=
  let h := Prod.mk.inj (IsSESource.unique h₁ h₂); Prod.ext (Fin.rev_inj.mp h.1) h.2
/-- An NW-source of `A` is unique whenever it exists. -/
theorem IsNWSource.unique {A : Matrix (Fin m) (Fin n) ℕ} {s₁ s₂ : Fin m × Fin n}
    (h₁ : IsNWSource A s₁) (h₂ : IsNWSource A s₂) : s₁ = s₂ :=
  let h := Prod.mk.inj (IsSESource.unique h₁ h₂)
  Prod.ext (Fin.rev_inj.mp h.1) (Fin.rev_inj.mp h.2)

/-- An SW-source of a `{0, 1}`-matrix with no zero lines lies at `(0, n - 1)`. -/
theorem IsSWSource.eq_corner_of_hasNoZeroLines {A : Matrix (Fin m) (Fin n) ℕ}
    (hzo : A.IsZeroOneValued) (hno : HasNoZeroLines A) {s : Fin m × Fin n}
    (hs : IsSWSource A s) : s.1.1 = 0 ∧ s.2.1 = n - 1 := by
  have h := IsSESource.eq_zero_zero_of_hasNoZeroLines
    ((isZeroOneValued_flipCols_iff A).mpr hzo) ((hasNoZeroLines_flipCols_iff A).mpr hno) hs
  dsimp only at h; rw [Fin.val_rev] at h; exact ⟨h.1, by omega⟩
/-- An NE-source of a `{0, 1}`-matrix with no zero lines lies at `(m - 1, 0)`. -/
theorem IsNESource.eq_corner_of_hasNoZeroLines {A : Matrix (Fin m) (Fin n) ℕ}
    (hzo : A.IsZeroOneValued) (hno : HasNoZeroLines A) {s : Fin m × Fin n}
    (hs : IsNESource A s) : s.1.1 = m - 1 ∧ s.2.1 = 0 := by
  have h := IsSESource.eq_zero_zero_of_hasNoZeroLines
    ((isZeroOneValued_flipRows_iff A).mpr hzo) ((hasNoZeroLines_flipRows_iff A).mpr hno) hs
  dsimp only at h; rw [Fin.val_rev] at h; exact ⟨by omega, h.2⟩
/-- An NW-source of a `{0, 1}`-matrix with no zero lines lies at `(m - 1, n - 1)`. -/
theorem IsNWSource.eq_corner_of_hasNoZeroLines {A : Matrix (Fin m) (Fin n) ℕ}
    (hzo : A.IsZeroOneValued) (hno : HasNoZeroLines A) {s : Fin m × Fin n}
    (hs : IsNWSource A s) : s.1.1 = m - 1 ∧ s.2.1 = n - 1 := by
  have h := IsSESource.eq_zero_zero_of_hasNoZeroLines
    ((isZeroOneValued_flipBoth_iff A).mpr hzo) ((hasNoZeroLines_flipBoth_iff A).mpr hno) hs
  dsimp only at h; rw [Fin.val_rev, Fin.val_rev] at h; exact ⟨by omega, by omega⟩

/-- In a polyomino with `A 0 0 = 1`, `(0, 0)` is an SE-source. -/
theorem polyomino_isSESource_of_zero_zero_eq_one {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsPolyomino A) (hm : 0 < m) (hn : 0 < n) (h00 : A ⟨0, hm⟩ ⟨0, hn⟩ = 1) :
    IsSESource A (⟨0, hm⟩, ⟨0, hn⟩) := by
  refine ⟨h00, fun p hp ↦ ?_⟩
  suffices ∀ k : ℕ, ∀ p : Fin m × Fin n, p.1.1 + p.2.1 = k → A p.1 p.2 = 1 →
      Relation.ReflTransGen (seStep A) (⟨0, hm⟩, ⟨0, hn⟩) p from this _ p rfl hp
  intro k; induction k with
  | zero =>
    intro p hk _; rw [(Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) :
      p = (⟨0, hm⟩, ⟨0, hn⟩))]
  | succ k ih =>
    intro p hk hp1
    obtain ⟨u, v, huv, hu, hnv⟩ := exists_exit_of_rookPath
      (fun q : Fin m × Fin n ↦ q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ q ≠ p)
      (hA.2.2.2 (⟨0, hm⟩, ⟨0, hn⟩) p h00 hp1)
      ⟨Fin.le_def.mpr (Nat.zero_le _), Fin.le_def.mpr (Nat.zero_le _), fun heq ↦ by
        have := congrArg (fun q : Fin m × Fin n ↦ q.1.1 + q.2.1) heq; dsimp at this; omega⟩
      (fun h ↦ h.2.2 rfl)
    rcases huv.2.2 with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
    · by_cases hv2 : v.2 ≤ p.2
      · have hvp : v = p := by by_contra hne; exact hnv ⟨hr ▸ hu.1, hv2, hne⟩
        exact (ih u (by have := congrArg (fun q ↦ q.1.1 + q.2.1) hvp; dsimp at *; omega) huv.1).tail
          ⟨huv.1, hp1, Or.inl ⟨hr.trans (congrArg Prod.fst hvp),
            hc.trans (congrArg (fun q ↦ q.2.1) hvp)⟩⟩
      · have hu2 : u.2 = p.2 := Fin.ext (by have := hu.2.1; have := not_le.mp hv2; omega)
        have hu1 : u.1.1 < p.1.1 :=
          Fin.lt_def.mp <| lt_of_le_of_ne hu.1 fun h ↦ hu.2.2 (Prod.ext h hu2)
        have hN := hA.left.col_eq_one_of_le_of_le p.2
          (i₁ := u.1) (i₂ := ⟨p.1.1 - 1, by omega⟩) (i₃ := p.1)
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt hu1)) (Fin.le_def.mpr (Nat.sub_le _ _))
          (hu2 ▸ huv.1) hp1
        exact (ih (⟨p.1.1 - 1, by omega⟩, p.2) (by dsimp; omega) hN).tail
          ⟨hN, hp1, Or.inr ⟨rfl, by dsimp; omega⟩⟩
    · exact absurd ⟨hr ▸ hu.1, le_trans (Fin.le_def.mpr (by omega)) hu.2.1, fun h ↦ by
        have := congrArg (fun q ↦ q.2.1) h; have := hu.2.1; omega⟩ hnv
    · by_cases hv1 : v.1 ≤ p.1
      · have hvp : v = p := by by_contra hne; exact hnv ⟨hv1, hc ▸ hu.2.1, hne⟩
        exact (ih u (by have := congrArg (fun q ↦ q.1.1 + q.2.1) hvp; dsimp at *; omega) huv.1).tail
          ⟨huv.1, hp1, Or.inr ⟨hc.trans (congrArg Prod.snd hvp),
            hr.trans (congrArg (fun q ↦ q.1.1) hvp)⟩⟩
      · have hu1 : u.1 = p.1 := Fin.ext (by have := hu.1; have := not_le.mp hv1; omega)
        have hu2 : u.2.1 < p.2.1 :=
          Fin.lt_def.mp <| lt_of_le_of_ne hu.2.1 fun h ↦ hu.2.2 (Prod.ext hu1 h)
        have hW := hA.left.row_eq_one_of_le_of_le p.1
          (j₁ := u.2) (j₂ := ⟨p.2.1 - 1, by omega⟩) (j₃ := p.2)
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt hu2)) (Fin.le_def.mpr (Nat.sub_le _ _))
          (hu1 ▸ huv.1) hp1
        exact (ih (p.1, ⟨p.2.1 - 1, by omega⟩) (by dsimp; omega) hW).tail
          ⟨hW, hp1, Or.inl ⟨rfl, by dsimp; omega⟩⟩
    · exact absurd ⟨le_trans (Fin.le_def.mpr (by omega)) hu.1, hc ▸ hu.2.1, fun h ↦ by
        have := congrArg (fun q ↦ q.1.1) h; have := hu.1; omega⟩ hnv

/-- In a polyomino `A`, `(0, 0)` is an SE-source iff `A 0 0 = 1`. -/
theorem polyomino_isSESource_iff_zero_zero_eq_one {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsPolyomino A) (hm : 0 < m) (hn : 0 < n) :
    IsSESource A (⟨0, hm⟩, ⟨0, hn⟩) ↔ A ⟨0, hm⟩ ⟨0, hn⟩ = 1 :=
  ⟨fun hs ↦ hs.1, polyomino_isSESource_of_zero_zero_eq_one hA hm hn⟩

private lemma fin_rev_zero (n : ℕ) (hn : 0 < n) :
    (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := Fin.ext (by simp)
private lemma fin_rev_last (n : ℕ) (hn : 0 < n) :
    (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n).rev = ⟨0, hn⟩ :=
  Fin.ext (by simp [Fin.val_rev]; omega)

/-- In a polyomino `A`, `(0, n - 1)` is an SW-source iff `A 0 (n - 1) = 1`. -/
theorem polyomino_isSWSource_iff_zero_last_eq_one {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsPolyomino A) (hm : 0 < m) (hn : 0 < n) :
    IsSWSource A (⟨0, hm⟩, ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ↔
      A ⟨0, hm⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1 := by
  rw [isSWSource_def, fin_rev_last n hn,
    polyomino_isSESource_iff_zero_zero_eq_one ((isPolyomino_flipCols_iff A).mpr hA) hm hn,
    flipCols_apply, fin_rev_zero n hn]
/-- In a polyomino with `A 0 (n - 1) = 1`, `(0, n - 1)` is an SW-source. -/
theorem polyomino_isSWSource_of_zero_last_eq_one {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsPolyomino A)
    (hm : 0 < m) (hn : 0 < n) (h0n : A ⟨0, hm⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1) :
    IsSWSource A (⟨0, hm⟩, ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) :=
  (polyomino_isSWSource_iff_zero_last_eq_one hA hm hn).mpr h0n
/-- In a polyomino `A`, `(m - 1, 0)` is an NE-source iff `A (m - 1) 0 = 1`. -/
theorem polyomino_isNESource_iff_last_zero_eq_one {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsPolyomino A) (hm : 0 < m) (hn : 0 < n) :
    IsNESource A (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, ⟨0, hn⟩) ↔
      A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨0, hn⟩ = 1 := by
  rw [isNESource_def, fin_rev_last m hm,
    polyomino_isSESource_iff_zero_zero_eq_one ((isPolyomino_flipRows_iff A).mpr hA) hm hn,
    flipRows_apply, fin_rev_zero m hm]
/-- In a polyomino with `A (m - 1) 0 = 1`, `(m - 1, 0)` is an NE-source. -/
theorem polyomino_isNESource_of_last_zero_eq_one {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsPolyomino A)
    (hm : 0 < m) (hn : 0 < n) (hm0 : A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨0, hn⟩ = 1) :
    IsNESource A (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, ⟨0, hn⟩) :=
  (polyomino_isNESource_iff_last_zero_eq_one hA hm hn).mpr hm0
/-- In a polyomino `A`, `(m - 1, n - 1)` is an NW-source iff `A (m - 1) (n - 1) = 1`. -/
theorem polyomino_isNWSource_iff_last_last_eq_one {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsPolyomino A) (hm : 0 < m) (hn : 0 < n) :
    IsNWSource A (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩,
      ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ↔
      A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1 := by
  rw [isNWSource_def, fin_rev_last m hm, fin_rev_last n hn,
    polyomino_isSESource_iff_zero_zero_eq_one ((isPolyomino_flipBoth_iff A).mpr hA) hm hn,
    flipBoth_apply, fin_rev_zero m hm, fin_rev_zero n hn]
/-- In a polyomino with `A (m - 1) (n - 1) = 1`, `(m - 1, n - 1)` is an NW-source. -/
theorem polyomino_isNWSource_of_last_last_eq_one {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsPolyomino A)
    (hm : 0 < m) (hn : 0 < n)
    (hmn : A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1) :
    IsNWSource A (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩,
      ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) :=
  (polyomino_isNWSource_iff_last_last_eq_one hA hm hn).mpr hmn

/-- `I₂` is convex, has no zero lines, and has `1`s at `(0, 0)` and `(1, 1)`, yet it is not
directed, showing that corner-`1` source characterizations require connectivity. -/
theorem convex_corner_one_not_source_of_disconnected :
    IsConvex (1 : Matrix (Fin 2) (Fin 2) ℕ) ∧ HasNoZeroLines (1 : Matrix (Fin 2) (Fin 2) ℕ) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℕ) 0 0 = 1 ∧ (1 : Matrix (Fin 2) (Fin 2) ℕ) 1 1 = 1 ∧
    ¬ IsDirected (1 : Matrix (Fin 2) (Fin 2) ℕ) := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℕ := 1
  have hconv : IsConvex I₂ := by decide
  have hno : HasNoZeroLines I₂ := by decide
  refine ⟨hconv, hno, rfl, rfl, fun hdir ↦ ?_⟩
  rcases Relation.ReflTransGen.cases_head
      ((IsDirected.isRookConnected hconv.isZeroOneValued hno hdir).2.2 (0, 0) (1, 1) rfl rfl) with
      h01 | ⟨⟨i, j⟩, hstep, _⟩
  · simp at h01
  · fin_cases i <;> fin_cases j <;> simp [rookAdj_def, I₂] at hstep

/-! ### 2. Directed convex uniqueness and $O(mn)$ reconstruction (`lem:balazs`) -/

private lemma exists_col_on_seStep {A : Matrix (Fin m) (Fin n) ℕ} {s q : Fin m × Fin n}
    (hs : A s.1 s.2 = 1) (hpath : Relation.ReflTransGen (seStep A) s q)
    {j : Fin n} (hsj : s.2 ≤ j) (hjq : j ≤ q.2) :
    ∃ r : Fin m, s.1 ≤ r ∧ r ≤ q.1 ∧ A r j = 1 := by
  induction hpath with
  | refl => exact ⟨s.1, le_rfl, le_rfl, (le_antisymm hjq hsj) ▸ hs⟩
  | @tail b c hsb hbc ih =>
    have hle : b.1 ≤ c.1 ∧ b.2 ≤ c.2 := hbc.2.2.elim
      (fun ⟨hr, _⟩ ↦ ⟨hr.le, Fin.le_def.mpr (by omega)⟩)
      (fun ⟨hc, _⟩ ↦ ⟨Fin.le_def.mpr (by omega), hc.le⟩)
    by_cases hjb : j ≤ b.2
    · obtain ⟨r, hr1, hr2, hrA⟩ := ih hjb; exact ⟨r, hr1, hr2.trans hle.1, hrA⟩
    · rcases hbc.2.2 with ⟨_, hc⟩ | ⟨hc, _⟩
      · exact ⟨c.1, (le_of_reflTransGen_seStep hsb).1.trans hle.1, le_rfl,
          (Fin.ext (by have := hjq; have : b.2 < j := lt_of_not_ge hjb; omega) : j = c.2) ▸
            hbc.2.1⟩
      · exact absurd (hc ▸ hjq) (not_le.mpr (lt_of_not_ge hjb))

private lemma exists_row_on_seStep {A : Matrix (Fin m) (Fin n) ℕ} {s q : Fin m × Fin n}
    (hs : A s.1 s.2 = 1) (hpath : Relation.ReflTransGen (seStep A) s q)
    {i : Fin m} (hsi : s.1 ≤ i) (hiq : i ≤ q.1) :
    ∃ c : Fin n, s.2 ≤ c ∧ c ≤ q.2 ∧ A i c = 1 := by
  have hT : ∀ {x y : Fin m × Fin n}, Relation.ReflTransGen (seStep A) x y →
      Relation.ReflTransGen (seStep Aᵀ) (x.2, x.1) (y.2, y.1) := fun hxy ↦
    hxy.rec Relation.ReflTransGen.refl
      fun _ hs ih ↦ ih.tail ⟨hs.1, hs.2.1, hs.2.2.elim Or.inr Or.inl⟩
  exact exists_col_on_seStep (A := Aᵀ) (s := (s.2, s.1)) hs (hT hpath) hsi hiq

private lemma inDiagram_iff_of_isSESource {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    {s : Fin m × Fin n} (hs : IsSESource A s) (p : Fin m × Fin n) :
    inDiagram A p ↔ p.1 < s.1 ∨ p.2 < s.2 ∨ (A.rowSum p.1 = 0 ∧ A.colSum p.2 = 0) := by
  have hz : ∀ i j, i < s.1 ∨ j < s.2 → A i j ≠ 1 := fun i j hij h1 ↦ by
    have := le_of_reflTransGen_seStep (hs.2 (i, j) h1)
    exact hij.elim (fun h ↦ absurd this.1 (not_le.mpr h)) (fun h ↦ absurd this.2 (not_le.mpr h))
  have hr0 : ∀ i, A.rowSum i = 0 ↔ ∀ j, A i j ≠ 1 := fun i ↦ by
    simp [rowSum_eq_card_filter hzo, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have hc0 : ∀ j, A.colSum j = 0 ↔ ∀ i, A i j ≠ 1 := fun j ↦ by
    simp [colSum_eq_card_filter hzo, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hp; by_cases h1 : p.1 < s.1; · exact Or.inl h1
    by_cases h2 : p.2 < s.2; · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ⟨(hr0 p.1).mpr fun j hj1 ↦ ?_, (hc0 p.2).mpr fun i hi1 ↦ ?_⟩)
    · by_cases hjp : j ≤ p.2; · exact hp.1 j hjp hj1
      obtain ⟨r, _, hrp, hr1⟩ :=
        exists_col_on_seStep hs.1 (hs.2 (p.1, j) hj1) (not_lt.mp h2) (lt_of_not_ge hjp).le
      exact hp.2 r hrp hr1
    · by_cases hip : i ≤ p.1; · exact hp.2 i hip hi1
      obtain ⟨c, _, hcp, hc1⟩ :=
        exists_row_on_seStep hs.1 (hs.2 (i, p.2) hi1) (not_lt.mp h1) (lt_of_not_ge hip).le
      exact hp.1 c hcp hc1
  · rintro (h1 | h2 | ⟨hR, hC⟩)
    · exact ⟨fun _ _ ↦ hz _ _ (Or.inl h1), fun _ hi' ↦ hz _ _ (Or.inl (hi'.trans_lt h1))⟩
    · exact ⟨fun _ hj' ↦ hz _ _ (Or.inr (hj'.trans_lt h2)), fun _ _ ↦ hz _ _ (Or.inr h2)⟩
    · exact ⟨fun j' _ ↦ (hr0 p.1).mp hR j', fun i' _ ↦ (hc0 p.2).mp hC i'⟩

private lemma nwRank_eq_of_isSESource {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    {s : Fin m × Fin n} (hs : IsSESource A s) {p : Fin m × Fin n} (hp : inDiagram A p) :
    nwRank A p = if p.1 < s.1 ∨ p.2 < s.2 then 0 else ∑ i : Fin m, A.rowSum i := by
  rw [inDiagram_iff_of_isSESource hzo hs] at hp; split_ifs with hlt
  · rw [nwRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ ⟨_, _, hqA⟩; have := le_of_reflTransGen_seStep (hs.2 q hqA)
    rcases hlt with h | h <;> omega
  · push Not at hlt; rcases hp with h1 | h2 | ⟨hr0, hc0⟩
    · exact absurd h1 (not_lt.mpr hlt.1)
    · exact absurd h2 (not_lt.mpr hlt.2)
    · simp only [rowSum_eq_card_filter hzo, colSum_eq_card_filter hzo,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hr0 hc0
      have htot : ∑ i : Fin m, A.rowSum i =
          (univ.filter fun q : Fin m × Fin n ↦ A q.1 q.2 = 1).card := by
        simp_rw [rowSum_eq_card_filter hzo, Finset.card_filter]; rw [Fintype.sum_prod_type]
      rw [htot, nwRank_def]; congr 1; ext q; simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨_, _, hq⟩ ↦ hq, fun hq ↦ ⟨?_, ?_, hq⟩⟩
      · by_contra hgt; exact hr0 (mem_univ _)
          (exists_row_on_seStep hs.1 (hs.2 q hq) hlt.1 (lt_of_not_ge hgt).le).choose_spec.2.2
      · by_contra hgt; exact hc0 (mem_univ _)
          (exists_col_on_seStep hs.1 (hs.2 q hq) hlt.2 (lt_of_not_ge hgt).le).choose_spec.2.2

/-- Diagram of a matrix with line sums `(R, S)` and an SE-source `s`. -/
@[expose] def diagramOfSESource (R : Fin m → ℕ) (S : Fin n → ℕ) (s : Fin m × Fin n) :
    Finset (Fin m × Fin n) :=
  univ.filter fun p : Fin m × Fin n ↦ p.1 < s.1 ∨ p.2 < s.2 ∨ (R p.1 = 0 ∧ S p.2 = 0)
lemma diagramOfSESource_def (R : Fin m → ℕ) (S : Fin n → ℕ) (s : Fin m × Fin n) :
    diagramOfSESource R S s =
      univ.filter fun p : Fin m × Fin n ↦ p.1 < s.1 ∨ p.2 < s.2 ∨ (R p.1 = 0 ∧ S p.2 = 0) := rfl
@[simp, grind =] lemma mem_diagramOfSESource_iff (R : Fin m → ℕ) (S : Fin n → ℕ)
    (s p : Fin m × Fin n) : p ∈ diagramOfSESource R S s ↔
      p.1 < s.1 ∨ p.2 < s.2 ∨ (R p.1 = 0 ∧ S p.2 = 0) := by simp [diagramOfSESource_def]

/-- Essential set of a matrix with line sums `(R, S)` and an SE-source `s`. -/
@[expose] def essentialSetOfSESource (R : Fin m → ℕ) (S : Fin n → ℕ) (s : Fin m × Fin n) :
    Finset (Fin m × Fin n) :=
  let D := diagramOfSESource R S s
  D.filter fun p ↦ (∀ h : p.1.1 + 1 < m, (⟨p.1.1 + 1, h⟩, p.2) ∉ D) ∧
    (∀ h : p.2.1 + 1 < n, (p.1, ⟨p.2.1 + 1, h⟩) ∉ D)
lemma essentialSetOfSESource_def (R : Fin m → ℕ) (S : Fin n → ℕ) (s : Fin m × Fin n) :
    essentialSetOfSESource R S s = (diagramOfSESource R S s).filter fun p ↦
      (∀ h : p.1.1 + 1 < m, (⟨p.1.1 + 1, h⟩, p.2) ∉ diagramOfSESource R S s) ∧
      (∀ h : p.2.1 + 1 < n, (p.1, ⟨p.2.1 + 1, h⟩) ∉ diagramOfSESource R S s) := rfl
@[simp, grind =] lemma mem_essentialSetOfSESource_iff (R : Fin m → ℕ) (S : Fin n → ℕ)
    (s p : Fin m × Fin n) : p ∈ essentialSetOfSESource R S s ↔ p ∈ diagramOfSESource R S s ∧
      (∀ h : p.1.1 + 1 < m, (⟨p.1.1 + 1, h⟩, p.2) ∉ diagramOfSESource R S s) ∧
      (∀ h : p.2.1 + 1 < n, (p.1, ⟨p.2.1 + 1, h⟩) ∉ diagramOfSESource R S s) := by
  simp [essentialSetOfSESource_def]

/-- Ranked essential set of a matrix with line sums `(R, S)` and an SE-source `s`. -/
@[expose] def rankedEssOfSESource (R : Fin m → ℕ) (S : Fin n → ℕ) (s : Fin m × Fin n) :
    Finset (Fin m × Fin n × ℕ) :=
  (essentialSetOfSESource R S s).image fun p ↦
    (p.1, p.2, if p.1 < s.1 ∨ p.2 < s.2 then 0 else ∑ i : Fin m, R i)
lemma rankedEssOfSESource_def (R : Fin m → ℕ) (S : Fin n → ℕ) (s : Fin m × Fin n) :
    rankedEssOfSESource R S s = (essentialSetOfSESource R S s).image fun p ↦
      (p.1, p.2, if p.1 < s.1 ∨ p.2 < s.2 then 0 else ∑ i : Fin m, R i) := rfl
@[simp, grind =] lemma mem_rankedEssOfSESource_iff (R : Fin m → ℕ) (S : Fin n → ℕ)
    (s : Fin m × Fin n) (t : Fin m × Fin n × ℕ) :
    t ∈ rankedEssOfSESource R S s ↔ (t.1, t.2.1) ∈ essentialSetOfSESource R S s ∧
      t.2.2 = if t.1 < s.1 ∨ t.2.1 < s.2 then 0 else ∑ i : Fin m, R i := by
  simp only [rankedEssOfSESource_def, mem_image, Prod.ext_iff]
  exact ⟨fun ⟨_, hp, h1, h2, h3⟩ ↦ ⟨h1 ▸ h2 ▸ hp, h1 ▸ h2 ▸ h3.symm⟩,
    fun ⟨hp, hr⟩ ↦ ⟨(t.1, t.2.1), hp, rfl, rfl, hr.symm⟩⟩

/-- For a `{0, 1}`-matrix `A` with SE-source `s`, `rankedEssentialSet A` equals
`rankedEssOfSESource A.rowSum A.colSum s`. -/
theorem rankedEssentialSet_eq_rankedEssOfSESource {A : Matrix (Fin m) (Fin n) ℕ}
    (hzo : A.IsZeroOneValued) {s : Fin m × Fin n} (hs : IsSESource A s) :
    rankedEssentialSet A = rankedEssOfSESource A.rowSum A.colSum s := by
  have hd : ∀ p, inDiagram A p ↔ p ∈ diagramOfSESource A.rowSum A.colSum s := fun p ↦ by
    rw [inDiagram_iff_of_isSESource hzo hs, mem_diagramOfSESource_iff]
  ext ⟨i, j, rk⟩; simp only [mem_rankedEssentialSet_iff, mem_rankedEssOfSESource_iff,
    inEssentialSet_iff, mem_essentialSetOfSESource_iff, hd]
  exact ⟨fun ⟨hp, hr⟩ ↦ ⟨hp, hr.trans (nwRank_eq_of_isSESource hzo hs ((hd _).mpr hp.1))⟩,
    fun ⟨hp, hr⟩ ↦ ⟨hp, hr.trans (nwRank_eq_of_isSESource hzo hs ((hd _).mpr hp.1)).symm⟩⟩

section ReconstructSESWNE
variable (R : Fin m → ℕ) (S : Fin n → ℕ)

/-- Constructive $O(mn)$ reconstruction from `(R, S)` and an SE-source `s`. -/
@[expose] def reconstructFromSESource (s : Fin m × Fin n) : Option (Matrix (Fin m) (Fin n) ℕ) :=
  reconstructFromRankedEss R S (rankedEssOfSESource R S s)
lemma reconstructFromSESource_def (s : Fin m × Fin n) :
    reconstructFromSESource R S s = reconstructFromRankedEss R S (rankedEssOfSESource R S s) := rfl
/-- Outer-step count of `reconstructFromSESource R S s`. -/
@[expose] def reconstructFromSESourceSteps (s : Fin m × Fin n) : ℕ :=
  reconstructFromRankedEssSteps R S (rankedEssOfSESource R S s)
lemma reconstructFromSESourceSteps_def (s : Fin m × Fin n) : reconstructFromSESourceSteps R S s =
    reconstructFromRankedEssSteps R S (rankedEssOfSESource R S s) := rfl
/-- **Theorem (`\ref{lem:balazs}`, SE):** `reconstructFromSESource` recovers `A`. -/
theorem reconstructFromSESource_eq {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {s : Fin m × Fin n} (hs : IsSESource A s) :
    reconstructFromSESource A.rowSum A.colSum s = some A := by
  rw [reconstructFromSESource_def,
    ← rankedEssentialSet_eq_rankedEssOfSESource hA.isZeroOneValued hs]
  exact reconstructFromRankedEss_eq hA
/-- `reconstructFromSESource` executes at most `m * n + 1` outer steps (`O(mn)`). -/
theorem reconstructFromSESourceSteps_le (s : Fin m × Fin n) :
    reconstructFromSESourceSteps R S s ≤ m * n + 1 :=
  reconstructFromRankedEssSteps_le R S (rankedEssOfSESource R S s)

private lemma reconstruct_flip_eq {A B : Matrix (Fin m) (Fin n) ℕ} (hB : IsConvex B)
    {s' : Fin m × Fin n} (hs' : IsSESource B s')
    (f : Matrix (Fin m) (Fin n) ℕ → Matrix (Fin m) (Fin n) ℕ) (hf : f B = A)
    {R' : Fin m → ℕ} {S' : Fin n → ℕ} (hR : B.rowSum = R') (hS : B.colSum = S') :
    (reconstructFromSESource R' S' s').map f = some A := by
  rw [← hR, ← hS, reconstructFromSESource_eq hB hs']; simp [hf]

/-- Constructive $O(mn)$ reconstruction from `(R, S)` and an SW-source `s`. -/
@[expose] def reconstructFromSWSource (s : Fin m × Fin n) : Option (Matrix (Fin m) (Fin n) ℕ) :=
  (reconstructFromSESource R (S ∘ Fin.rev) (s.1, s.2.rev)).map flipCols
lemma reconstructFromSWSource_def (s : Fin m × Fin n) : reconstructFromSWSource R S s =
    (reconstructFromSESource R (S ∘ Fin.rev) (s.1, s.2.rev)).map flipCols := rfl
/-- Outer-step count of `reconstructFromSWSource R S s`. -/
@[expose] def reconstructFromSWSourceSteps (s : Fin m × Fin n) : ℕ :=
  reconstructFromSESourceSteps R (S ∘ Fin.rev) (s.1, s.2.rev)
lemma reconstructFromSWSourceSteps_def (s : Fin m × Fin n) : reconstructFromSWSourceSteps R S s =
    reconstructFromSESourceSteps R (S ∘ Fin.rev) (s.1, s.2.rev) := rfl
/-- **Theorem (`\ref{lem:balazs}`, SW):** `reconstructFromSWSource` recovers `A`. -/
theorem reconstructFromSWSource_eq {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {s : Fin m × Fin n} (hs : IsSWSource A s) :
    reconstructFromSWSource A.rowSum A.colSum s = some A :=
  reconstruct_flip_eq ((isConvex_flipCols_iff A).mpr hA) hs flipCols (flipCols_flipCols A)
    (funext (rowSum_flipCols A)) (funext (colSum_flipCols A))
/-- `reconstructFromSWSource` executes at most `m * n + 1` outer steps (`O(mn)`). -/
theorem reconstructFromSWSourceSteps_le (s : Fin m × Fin n) :
    reconstructFromSWSourceSteps R S s ≤ m * n + 1 :=
  reconstructFromSESourceSteps_le R (S ∘ Fin.rev) (s.1, s.2.rev)

/-- Constructive $O(mn)$ reconstruction from `(R, S)` and an NE-source `s`. -/
@[expose] def reconstructFromNESource (s : Fin m × Fin n) : Option (Matrix (Fin m) (Fin n) ℕ) :=
  (reconstructFromSESource (R ∘ Fin.rev) S (s.1.rev, s.2)).map flipRows
lemma reconstructFromNESource_def (s : Fin m × Fin n) : reconstructFromNESource R S s =
    (reconstructFromSESource (R ∘ Fin.rev) S (s.1.rev, s.2)).map flipRows := rfl
/-- Outer-step count of `reconstructFromNESource R S s`. -/
@[expose] def reconstructFromNESourceSteps (s : Fin m × Fin n) : ℕ :=
  reconstructFromSESourceSteps (R ∘ Fin.rev) S (s.1.rev, s.2)
lemma reconstructFromNESourceSteps_def (s : Fin m × Fin n) : reconstructFromNESourceSteps R S s =
    reconstructFromSESourceSteps (R ∘ Fin.rev) S (s.1.rev, s.2) := rfl
/-- **Theorem (`\ref{lem:balazs}`, NE):** `reconstructFromNESource` recovers `A`. -/
theorem reconstructFromNESource_eq {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {s : Fin m × Fin n} (hs : IsNESource A s) :
    reconstructFromNESource A.rowSum A.colSum s = some A :=
  reconstruct_flip_eq ((isConvex_flipRows_iff A).mpr hA) hs flipRows (flipRows_flipRows A)
    (funext (rowSum_flipRows A)) (funext (colSum_flipRows A))
/-- `reconstructFromNESource` executes at most `m * n + 1` outer steps (`O(mn)`). -/
theorem reconstructFromNESourceSteps_le (s : Fin m × Fin n) :
    reconstructFromNESourceSteps R S s ≤ m * n + 1 :=
  reconstructFromSESourceSteps_le (R ∘ Fin.rev) S (s.1.rev, s.2)

/-- Constructive $O(mn)$ reconstruction from `(R, S)` and an NW-source `s`. -/
@[expose] def reconstructFromNWSource (s : Fin m × Fin n) : Option (Matrix (Fin m) (Fin n) ℕ) :=
  (reconstructFromSESource (R ∘ Fin.rev) (S ∘ Fin.rev) (s.1.rev, s.2.rev)).map flipBoth
lemma reconstructFromNWSource_def (s : Fin m × Fin n) : reconstructFromNWSource R S s =
    (reconstructFromSESource (R ∘ Fin.rev) (S ∘ Fin.rev) (s.1.rev, s.2.rev)).map flipBoth := rfl
/-- Outer-step count of `reconstructFromNWSource R S s`. -/
@[expose] def reconstructFromNWSourceSteps (s : Fin m × Fin n) : ℕ :=
  reconstructFromSESourceSteps (R ∘ Fin.rev) (S ∘ Fin.rev) (s.1.rev, s.2.rev)
lemma reconstructFromNWSourceSteps_def (s : Fin m × Fin n) : reconstructFromNWSourceSteps R S s =
    reconstructFromSESourceSteps (R ∘ Fin.rev) (S ∘ Fin.rev) (s.1.rev, s.2.rev) := rfl
/-- **Theorem (`\ref{lem:balazs}`, NW):** `reconstructFromNWSource` recovers `A`. -/
theorem reconstructFromNWSource_eq {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {s : Fin m × Fin n} (hs : IsNWSource A s) :
    reconstructFromNWSource A.rowSum A.colSum s = some A :=
  reconstruct_flip_eq ((isConvex_flipBoth_iff A).mpr hA) hs flipBoth (flipBoth_flipBoth A)
    (funext (rowSum_flipBoth A)) (funext (colSum_flipBoth A))
/-- `reconstructFromNWSource` executes at most `m * n + 1` outer steps (`O(mn)`). -/
theorem reconstructFromNWSourceSteps_le (s : Fin m × Fin n) :
    reconstructFromNWSourceSteps R S s ≤ m * n + 1 :=
  reconstructFromSESourceSteps_le (R ∘ Fin.rev) (S ∘ Fin.rev) (s.1.rev, s.2.rev)

end ReconstructSESWNE

/-- **Theorem (`\ref{lem:balazs}`, SE):** Equal `(R, S)` and SE-source `s` give uniqueness. -/
theorem IsSESource.unique_of_rowSum_colSum {A B : Matrix (Fin m) (Fin n) ℕ}
    (hAC : IsConvex A) (hBC : IsConvex B) (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum)
    {s : Fin m × Fin n} (hsA : IsSESource A s) (hsB : IsSESource B s) : A = B := by
  have := (reconstructFromSESource_eq hAC hsA).symm.trans
    (by rw [hR, hS, reconstructFromSESource_eq hBC hsB]); exact Option.some.inj this
/-- **Theorem (`\ref{lem:balazs}`, SW):** Equal `(R, S)` and SW-source `s` give uniqueness. -/
theorem IsSWSource.unique_of_rowSum_colSum {A B : Matrix (Fin m) (Fin n) ℕ}
    (hAC : IsConvex A) (hBC : IsConvex B) (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum)
    {s : Fin m × Fin n} (hsA : IsSWSource A s) (hsB : IsSWSource B s) : A = B := by
  have := (reconstructFromSWSource_eq hAC hsA).symm.trans
    (by rw [hR, hS, reconstructFromSWSource_eq hBC hsB]); exact Option.some.inj this
/-- **Theorem (`\ref{lem:balazs}`, NE):** Equal `(R, S)` and NE-source `s` give uniqueness. -/
theorem IsNESource.unique_of_rowSum_colSum {A B : Matrix (Fin m) (Fin n) ℕ}
    (hAC : IsConvex A) (hBC : IsConvex B) (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum)
    {s : Fin m × Fin n} (hsA : IsNESource A s) (hsB : IsNESource B s) : A = B := by
  have := (reconstructFromNESource_eq hAC hsA).symm.trans
    (by rw [hR, hS, reconstructFromNESource_eq hBC hsB]); exact Option.some.inj this
/-- **Theorem (`\ref{lem:balazs}`, NW):** Equal `(R, S)` and NW-source `s` give uniqueness. -/
theorem IsNWSource.unique_of_rowSum_colSum {A B : Matrix (Fin m) (Fin n) ℕ}
    (hAC : IsConvex A) (hBC : IsConvex B) (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum)
    {s : Fin m × Fin n} (hsA : IsNWSource A s) (hsB : IsNWSource B s) : A = B := by
  have := (reconstructFromNWSource_eq hAC hsA).symm.trans
    (by rw [hR, hS, reconstructFromNWSource_eq hBC hsB]); exact Option.some.inj this

/-- **Theorem (`\ref{lem:balazs}`, directed):** Directed convex matrices in $\mathcal{A}(R, S)$
with matching source position and direction coincide. -/
theorem IsDirected.unique_of_rowSum_colSum {A B : Matrix (Fin m) (Fin n) ℕ}
    (hAC : IsConvex A) (hBC : IsConvex B) (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum)
    {s : Fin m × Fin n}
    (hdir : (IsSESource A s ∧ IsSESource B s) ∨ (IsSWSource A s ∧ IsSWSource B s) ∨
      (IsNESource A s ∧ IsNESource B s) ∨ (IsNWSource A s ∧ IsNWSource B s)) : A = B := by
  rcases hdir with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
    exact hA.unique_of_rowSum_colSum hAC hBC hR hS hB

private lemma isSESource_of_isDirectionalSource_zero_zero {B : Matrix (Fin m) (Fin n) ℕ}
    (hBzo : B.IsZeroOneValued) (hBno : HasNoZeroLines B) {s : Fin m × Fin n}
    (hs0 : s.1.1 = 0 ∧ s.2.1 = 0) (hsB : IsDirectionalSource B s) : IsSESource B s := by
  rcases hsB with hse | hsw | hne | hnw
  · exact hse
  · have hc := hsw.eq_corner_of_hasNoZeroLines hBzo hBno
    have hn1 : n = 1 := by have := Fin.pos s.2; omega
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have hflip : flipCols B = B := by ext i j; simp [Subsingleton.elim j.rev j]
    have hpt : (s.1, s.2.rev) = s := Prod.ext rfl (Subsingleton.elim _ _)
    rw [isSWSource_def, hflip, hpt] at hsw
    exact hsw
  · have hc := hne.eq_corner_of_hasNoZeroLines hBzo hBno
    have hm1 : m = 1 := by have := Fin.pos s.1; omega
    have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have hflip : flipRows B = B := by ext i j; simp [Subsingleton.elim i.rev i]
    have hpt : (s.1.rev, s.2) = s := Prod.ext (Subsingleton.elim _ _) rfl
    rw [isNESource_def, hflip, hpt] at hne
    exact hne
  · have hc := hnw.eq_corner_of_hasNoZeroLines hBzo hBno
    have hm1 : m = 1 := by have := Fin.pos s.1; omega
    have hn1 : n = 1 := by have := Fin.pos s.2; omega
    have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have hflip : flipBoth B = B := by
      ext i j; simp [Subsingleton.elim i.rev i, Subsingleton.elim j.rev j]
    have hpt : (s.1.rev, s.2.rev) = s := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [isNWSource_def, hflip, hpt] at hnw
    exact hnw

private lemma isDirectionalSource_flipCols {B : Matrix (Fin m) (Fin n) ℕ} {s : Fin m × Fin n}
    (hs : IsDirectionalSource B s) : IsDirectionalSource (flipCols B) (s.1, s.2.rev) := by
  have h1 : flipBoth (flipCols B) = flipRows B := by ext i j; simp
  have h2 : flipRows (flipCols B) = flipBoth B := by ext i j; simp
  rcases hs with hse | hsw | hne | hnw
  · refine Or.inr (Or.inl ?_)
    rw [isSWSource_def, flipCols_flipCols, Fin.rev_rev]; exact hse
  · exact Or.inl hsw
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [isNWSource_def, h1, Fin.rev_rev]; exact hne
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [isNESource_def, h2]; exact hnw

private lemma isDirectionalSource_flipRows {B : Matrix (Fin m) (Fin n) ℕ} {s : Fin m × Fin n}
    (hs : IsDirectionalSource B s) : IsDirectionalSource (flipRows B) (s.1.rev, s.2) := by
  have h1 : flipBoth (flipRows B) = flipCols B := by ext i j; simp
  have h2 : flipCols (flipRows B) = flipBoth B := rfl
  rcases hs with hse | hsw | hne | hnw
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [isNESource_def, flipRows_flipRows, Fin.rev_rev]; exact hse
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [isNWSource_def, h1, Fin.rev_rev]; exact hsw
  · exact Or.inl hne
  · refine Or.inr (Or.inl ?_)
    rw [isSWSource_def, h2]; exact hnw

private lemma isDirectionalSource_flipBoth {B : Matrix (Fin m) (Fin n) ℕ} {s : Fin m × Fin n}
    (hs : IsDirectionalSource B s) : IsDirectionalSource (flipBoth B) (s.1.rev, s.2.rev) := by
  have h1 : flipCols (flipBoth B) = flipRows B := by ext i j; simp
  have h2 : flipRows (flipBoth B) = flipCols B := by ext i j; simp
  rcases hs with hse | hsw | hne | hnw
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [isNWSource_def, flipBoth_flipBoth, Fin.rev_rev, Fin.rev_rev]; exact hse
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [isNESource_def, h2, Fin.rev_rev]; exact hsw
  · refine Or.inr (Or.inl ?_)
    rw [isSWSource_def, h1, Fin.rev_rev]; exact hne
  · exact Or.inl hnw

/-- **Theorem (`\ref{lem:balazs}`, directional source with positive line sums):** Two convex
matrices in $\mathcal{A}(R, S)$ with no zero lines and a directional source at `s` coincide,
even without matching the four source orientations beforehand (covering `m = 1` and `n = 1`
where corners coalesce). -/
theorem IsDirectionalSource.unique_of_rowSum_colSum_of_hasNoZeroLines
    {A B : Matrix (Fin m) (Fin n) ℕ} (hAC : IsConvex A) (hBC : IsConvex B)
    (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum)
    (hnoA : HasNoZeroLines A) (hnoB : HasNoZeroLines B)
    {s : Fin m × Fin n} (hsA : IsDirectionalSource A s) (hsB : IsDirectionalSource B s) :
    A = B := by
  have hse : ∀ {X Y : Matrix (Fin m) (Fin n) ℕ}, IsConvex X → IsConvex Y →
      X.rowSum = Y.rowSum → X.colSum = Y.colSum → HasNoZeroLines X → HasNoZeroLines Y →
      ∀ {t : Fin m × Fin n}, IsSESource X t → IsDirectionalSource Y t → X = Y := by
    intro X Y hXC hYC hXR hXS hXno hYno t htX htY
    have ht0 := htX.eq_zero_zero_of_hasNoZeroLines hXC.isZeroOneValued hXno
    have htY_se := isSESource_of_isDirectionalSource_zero_zero
      hYC.isZeroOneValued hYno ht0 htY
    exact htX.unique_of_rowSum_colSum hXC hYC hXR hXS htY_se
  rcases hsA with hA | hA | hA | hA
  · exact hse hAC hBC hR hS hnoA hnoB hA hsB
  · have heq := hse ((isConvex_flipCols_iff A).mpr hAC) ((isConvex_flipCols_iff B).mpr hBC)
      (funext fun i ↦ by simp [hR]) (funext fun j ↦ by simp [hS])
      ((hasNoZeroLines_flipCols_iff A).mpr hnoA) ((hasNoZeroLines_flipCols_iff B).mpr hnoB)
      hA (isDirectionalSource_flipCols hsB)
    simpa using congrArg flipCols heq
  · have heq := hse ((isConvex_flipRows_iff A).mpr hAC) ((isConvex_flipRows_iff B).mpr hBC)
      (funext fun i ↦ by simp [hR]) (funext fun j ↦ by simp [hS])
      ((hasNoZeroLines_flipRows_iff A).mpr hnoA) ((hasNoZeroLines_flipRows_iff B).mpr hnoB)
      hA (isDirectionalSource_flipRows hsB)
    simpa using congrArg flipRows heq
  · have heq := hse ((isConvex_flipBoth_iff A).mpr hAC) ((isConvex_flipBoth_iff B).mpr hBC)
      (funext fun i ↦ by simp [hR]) (funext fun j ↦ by simp [hS])
      ((hasNoZeroLines_flipBoth_iff A).mpr hnoA) ((hasNoZeroLines_flipBoth_iff B).mpr hnoB)
      hA (isDirectionalSource_flipBoth hsB)
    simpa using congrArg flipBoth heq

/-- **Theorem (`\ref{lem:balazs}`, `IsDirected` with positive line sums):** Alias for
`IsDirectionalSource.unique_of_rowSum_colSum_of_hasNoZeroLines`. -/
theorem IsDirected.unique_of_rowSum_colSum_pos
    {A B : Matrix (Fin m) (Fin n) ℕ} (hAC : IsConvex A) (hBC : IsConvex B)
    (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum)
    (hnoA : HasNoZeroLines A) (hnoB : HasNoZeroLines B)
    {s : Fin m × Fin n} (hsA : IsDirectionalSource A s) (hsB : IsDirectionalSource B s) :
    A = B :=
  IsDirectionalSource.unique_of_rowSum_colSum_of_hasNoZeroLines
    hAC hBC hR hS hnoA hnoB hsA hsB

/-- **Theorem (`\ref{lem:balazs}`, `(0, 0)`):** Polyominoes with `(R, S)` and `A 0 0 = 1` match. -/
theorem polyomino_unique_of_zero_zero {A B : Matrix (Fin m) (Fin n) ℕ} (hAP : IsPolyomino A)
    (hBP : IsPolyomino B) (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum)
    (hm : 0 < m) (hn : 0 < n) (hA00 : A ⟨0, hm⟩ ⟨0, hn⟩ = 1) (hB00 : B ⟨0, hm⟩ ⟨0, hn⟩ = 1) :
    A = B := IsSESource.unique_of_rowSum_colSum hAP.1 hBP.1 hR hS
  (polyomino_isSESource_of_zero_zero_eq_one hAP hm hn hA00)
  (polyomino_isSESource_of_zero_zero_eq_one hBP hm hn hB00)
/-- **Theorem (`\ref{lem:balazs}`, `(0, n - 1)`):** Equal `(R, S)` and `1` at `(0, n - 1)`. -/
theorem polyomino_unique_of_zero_last {A B : Matrix (Fin m) (Fin n) ℕ} (hAP : IsPolyomino A)
    (hBP : IsPolyomino B) (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum)
    (hm : 0 < m) (hn : 0 < n) (hA0n : A ⟨0, hm⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1)
    (hB0n : B ⟨0, hm⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1) : A = B :=
  IsSWSource.unique_of_rowSum_colSum hAP.1 hBP.1 hR hS
    (polyomino_isSWSource_of_zero_last_eq_one hAP hm hn hA0n)
    (polyomino_isSWSource_of_zero_last_eq_one hBP hm hn hB0n)
/-- **Theorem (`\ref{lem:balazs}`, `(m - 1, 0)`):** Equal `(R, S)` and `1` at `(m - 1, 0)`. -/
theorem polyomino_unique_of_last_zero {A B : Matrix (Fin m) (Fin n) ℕ} (hAP : IsPolyomino A)
    (hBP : IsPolyomino B) (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum)
    (hm : 0 < m) (hn : 0 < n) (hAm0 : A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨0, hn⟩ = 1)
    (hBm0 : B ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨0, hn⟩ = 1) : A = B :=
  IsNESource.unique_of_rowSum_colSum hAP.1 hBP.1 hR hS
    (polyomino_isNESource_of_last_zero_eq_one hAP hm hn hAm0)
    (polyomino_isNESource_of_last_zero_eq_one hBP hm hn hBm0)
/-- **Theorem (`\ref{lem:balazs}`, `(m - 1, n - 1)`):** Equal `(R, S)` and `1` at `(m-1, n-1)`. -/
theorem polyomino_unique_of_last_last {A B : Matrix (Fin m) (Fin n) ℕ} (hAP : IsPolyomino A)
    (hBP : IsPolyomino B) (hR : A.rowSum = B.rowSum) (hS : A.colSum = B.colSum)
    (hm : 0 < m) (hn : 0 < n)
    (hAmn : A ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1)
    (hBmn : B ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1) :
    A = B := IsNWSource.unique_of_rowSum_colSum hAP.1 hBP.1 hR hS
  (polyomino_isNWSource_of_last_last_eq_one hAP hm hn hAmn)
  (polyomino_isNWSource_of_last_last_eq_one hBP hm hn hBmn)

/-! ### 3. Example `\ref{ex:source}` -/

/-- Row sum vector `R = (1, 3, 4, 3, 1)` of Example `\ref{ex:source}`. -/
@[expose] def exSourceR : Fin 5 → ℕ := ![1, 3, 4, 3, 1]
lemma exSourceR_def : exSourceR = ![1, 3, 4, 3, 1] := rfl
/-- Column sum vector `S = (1, 2, 4, 3, 2)` of Example `\ref{ex:source}`. -/
@[expose] def exSourceS : Fin 5 → ℕ := ![1, 2, 4, 3, 2]
lemma exSourceS_def : exSourceS = ![1, 2, 4, 3, 2] := rfl
/-- First matrix `A₁` of Example `\ref{ex:source}`: a polyomino in `C(R, S)` with no source. -/
@[expose] def exSourceA1 : Matrix (Fin 5) (Fin 5) ℕ := Matrix.of ![![0, 0, 0, 1, 0],
  ![0, 0, 1, 1, 1], ![0, 1, 1, 1, 1], ![1, 1, 1, 0, 0], ![0, 0, 1, 0, 0]]
lemma exSourceA1_def : exSourceA1 = Matrix.of ![![0, 0, 0, 1, 0], ![0, 0, 1, 1, 1],
    ![0, 1, 1, 1, 1], ![1, 1, 1, 0, 0], ![0, 0, 1, 0, 0]] := rfl
/-- Second matrix `A₂` of Example `\ref{ex:source}`: a polyomino in `C(R, S)` with NW-source
`(4, 4)` (1-indexed `(5, 5)`). -/
@[expose] def exSourceA2 : Matrix (Fin 5) (Fin 5) ℕ := Matrix.of ![![0, 0, 1, 0, 0],
  ![0, 1, 1, 1, 0], ![1, 1, 1, 1, 0], ![0, 0, 1, 1, 1], ![0, 0, 0, 0, 1]]
lemma exSourceA2_def : exSourceA2 = Matrix.of ![![0, 0, 1, 0, 0], ![0, 1, 1, 1, 0],
    ![1, 1, 1, 1, 0], ![0, 0, 1, 1, 1], ![0, 0, 0, 0, 1]] := rfl

/-- `exSourceA1` belongs to `convexClass exSourceR exSourceS`. -/
theorem exSourceA1_mem_convexClass : exSourceA1 ∈ convexClass exSourceR exSourceS :=
  ⟨by decide, funext fun i ↦ by fin_cases i <;> decide, funext fun j ↦ by fin_cases j <;> decide⟩
/-- `exSourceA2` belongs to `convexClass exSourceR exSourceS`. -/
theorem exSourceA2_mem_convexClass : exSourceA2 ∈ convexClass exSourceR exSourceS :=
  ⟨by decide, funext fun i ↦ by fin_cases i <;> decide, funext fun j ↦ by fin_cases j <;> decide⟩

private lemma rookAdj_symm_path {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : Relation.ReflTransGen (rookAdj A) p q) : Relation.ReflTransGen (rookAdj A) q p :=
  h.rec Relation.ReflTransGen.refl fun _ hs ih ↦ Relation.ReflTransGen.head (rookAdj_symm hs) ih

private def stepToward2 (k : Fin 5) : Fin 5 :=
  ⟨if k.1 < 2 then k.1 + 1 else k.1 - 1, by have := k.2; split_ifs <;> omega⟩

private lemma exSourceA1_rook_to_center (p : Fin 5 × Fin 5) (hp : exSourceA1 p.1 p.2 = 1) :
    Relation.ReflTransGen (rookAdj exSourceA1) (2, 2) p := by
  have hlt : ∀ k : Fin 5, k ≠ 2 →
      ((stepToward2 k).1 - 2) + (2 - (stepToward2 k).1) < (k.1 - 2) + (2 - k.1) ∧
      ((stepToward2 k).1 + 1 = k.1 ∨ k.1 + 1 = (stepToward2 k).1) := by decide
  have hs : ∀ i j : Fin 5, exSourceA1 i j = 1 → (i = 2 ∧ j = 2) ∨
      (i ≠ 2 ∧ exSourceA1 (stepToward2 i) j = 1) ∨
      (j ≠ 2 ∧ exSourceA1 i (stepToward2 j) = 1) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  suffices ∀ k : ℕ, ∀ q : Fin 5 × Fin 5,
      (q.1.1 - 2) + (2 - q.1.1) + (q.2.1 - 2) + (2 - q.2.1) = k →
      exSourceA1 q.1 q.2 = 1 → Relation.ReflTransGen (rookAdj exSourceA1) (2, 2) q from
    this _ p rfl hp
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro q hk hq; rcases hs q.1 q.2 hq with ⟨h1, h2⟩ | ⟨hne, hr⟩ | ⟨hne, hc⟩
    · rw [(Prod.ext h1 h2 : q = (2, 2))]
    · exact (ih _ (by have := hlt q.1 hne; dsimp only; omega) (stepToward2 q.1, q.2) rfl hr).tail
        ⟨hr, hq, Or.inr ⟨rfl, (hlt q.1 hne).2⟩⟩
    · exact (ih _ (by have := hlt q.2 hne; dsimp only; omega) (q.1, stepToward2 q.2) rfl hc).tail
        ⟨hc, hq, Or.inl ⟨rfl, (hlt q.2 hne).2⟩⟩

/-- `exSourceA1` is a polyomino. -/
theorem exSourceA1_isPolyomino : IsPolyomino exSourceA1 :=
  have hc : IsConvex exSourceA1 := exSourceA1_mem_convexClass.1
  ⟨hc, hc.isZeroOneValued, by decide, fun p q hp hq ↦
    (rookAdj_symm_path (exSourceA1_rook_to_center p hp)).trans (exSourceA1_rook_to_center q hq)⟩

/-- `exSourceA1` is not directed (all four corners are `0`). -/
theorem exSourceA1_not_isDirected : ¬ IsDirected exSourceA1 := by
  have hzo := exSourceA1_isPolyomino.1.isZeroOneValued; have hno := exSourceA1_isPolyomino.2.2.1
  rintro ⟨⟨i, j⟩, hs | hs | hs | hs⟩
  · have h := hs.eq_zero_zero_of_hasNoZeroLines hzo hno
    cases (Fin.ext h.1 : i = 0); cases (Fin.ext h.2 : j = 0); exact absurd hs.1 (by decide)
  · have h := hs.eq_corner_of_hasNoZeroLines hzo hno
    have h1 : exSourceA1 i j = 1 := by simpa [isSWSource_def] using hs.1
    cases (Fin.ext h.1 : i = 0); cases (Fin.ext h.2 : j = 4); exact absurd h1 (by decide)
  · have h := hs.eq_corner_of_hasNoZeroLines hzo hno
    have h1 : exSourceA1 i j = 1 := by simpa [isNESource_def] using hs.1
    cases (Fin.ext h.1 : i = 4); cases (Fin.ext h.2 : j = 0); exact absurd h1 (by decide)
  · have h := hs.eq_corner_of_hasNoZeroLines hzo hno
    have h1 : exSourceA1 i j = 1 := by simpa [isNWSource_def] using hs.1
    cases (Fin.ext h.1 : i = 4); cases (Fin.ext h.2 : j = 4); exact absurd h1 (by decide)

/-- `(4, 4)` (1-indexed `(5, 5)`) is an NW-source of `exSourceA2`. -/
theorem exSourceA2_isNWSource : IsNWSource exSourceA2 (⟨4, by decide⟩, ⟨4, by decide⟩) := by
  rw [isNWSource_def]; refine ⟨by decide, fun p hp ↦ ?_⟩
  have hstep : ∀ i j : Fin 5, flipBoth exSourceA2 i j = 1 → (i = 0 ∧ j = 0) ∨
      (0 < i.1 ∧ flipBoth exSourceA2 ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ j = 1) ∨
      (0 < j.1 ∧ flipBoth exSourceA2 i ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ = 1) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  suffices ∀ k : ℕ, ∀ q : Fin 5 × Fin 5, q.1.1 + q.2.1 = k → flipBoth exSourceA2 q.1 q.2 = 1 →
      Relation.ReflTransGen (seStep (flipBoth exSourceA2)) (0, 0) q from this _ p rfl hp
  intro k; induction k with
  | zero =>
    intro q hk _
    rw [(Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) : q = (0, 0))]
  | succ k ih =>
    intro q hk hq; rcases hstep q.1 q.2 hq with ⟨h0, h1⟩ | ⟨hi, hB'⟩ | ⟨hj, hB'⟩
    · have hq0 : q = (0, 0) := Prod.ext h0 h1; simp [hq0] at hk
    · exact (ih (⟨q.1.1 - 1, by omega⟩, q.2) (by dsimp; omega) hB').tail
        ⟨hB', hq, Or.inr ⟨rfl, by dsimp; omega⟩⟩
    · exact (ih (q.1, ⟨q.2.1 - 1, by omega⟩) (by dsimp; omega) hB').tail
        ⟨hB', hq, Or.inl ⟨rfl, by dsimp; omega⟩⟩

/-- `exSourceA2` is a polyomino. -/
theorem exSourceA2_isPolyomino : IsPolyomino exSourceA2 :=
  ⟨exSourceA2_mem_convexClass.1,
    exSourceA2_isNWSource.isRookConnected exSourceA2_mem_convexClass.1.isZeroOneValued (by decide)⟩

/-- `reconstructFromNWSource` reconstructs `exSourceA2` from `exSourceR`, `exSourceS`, and its
NW-source `(4, 4)`. -/
theorem reconstructFromNWSource_exSource :
    reconstructFromNWSource exSourceR exSourceS (⟨4, by decide⟩, ⟨4, by decide⟩) =
      some exSourceA2 := by
  have hm := exSourceA2_mem_convexClass; rw [← hm.2.1, ← hm.2.2]
  exact reconstructFromNWSource_eq hm.1 exSourceA2_isNWSource

/-! ### 4. Ferrers arrays and polyomino essential sets (`lem:epi`, `cor:new`, `cor:new2`) -/

/-- A `Finset (Fin m × Fin n)` of positions is a *Ferrers array* `F(U)` if `(i, j) ∈ F ↔ j.1 < U i`
for some antitone `U : Fin m → ℕ`. -/
def IsFerrersArray (F : Finset (Fin m × Fin n)) : Prop :=
  ∃ U : Fin m → ℕ, Antitone U ∧ ∀ i : Fin m, ∀ j : Fin n, (i, j) ∈ F ↔ j.1 < U i
lemma isFerrersArray_def (F : Finset (Fin m × Fin n)) :
    IsFerrersArray F ↔ ∃ U : Fin m → ℕ, Antitone U ∧
      ∀ i : Fin m, ∀ j : Fin n, (i, j) ∈ F ↔ j.1 < U i := Iff.rfl
@[simp, grind =] lemma isFerrersArray_iff (F : Finset (Fin m × Fin n)) :
    IsFerrersArray F ↔ ∃ U : Fin m → ℕ, Antitone U ∧
      ∀ i : Fin m, ∀ j : Fin n, (i, j) ∈ F ↔ j.1 < U i := Iff.rfl

private lemma lt_conjugateTuple_iff_of_antitone {p q : ℕ} {f : Fin p → ℕ} (hf : Antitone f)
    (x : Fin p) (y : Fin q) :
    x.1 < Matrix.conjugateTuple q f y ↔ y.1 < f x := by
  rw [Matrix.conjugateTuple_apply]
  constructor
  · intro hlt
    by_contra hle
    have hsub : univ.filter (fun x' : Fin p ↦ y.1 < f x') ⊆ Finset.Iio x := by
      intro x' hx'
      simp only [mem_filter, mem_univ, true_and, Finset.mem_Iio] at hx' ⊢
      by_contra hxx'
      exact absurd (lt_of_lt_of_le hx' (hf (not_lt.mp hxx'))) (not_lt.mpr (not_lt.mp hle))
    have hcard := card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega
  · intro hlt
    have hsub : Finset.Iic x ⊆ univ.filter (fun x' : Fin p ↦ y.1 < f x') := by
      intro x' hx'
      simp only [Finset.mem_Iic, mem_filter, mem_univ, true_and] at hx' ⊢
      exact lt_of_lt_of_le hlt (hf hx')
    have hcard := card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega

/-- A `Finset (Fin m × Fin n)` is a Ferrers array iff it is the support of `1`s of
`Matrix.ferrersMatrix m c` for some antitone column-height tuple `c : Fin n → ℕ`. -/
theorem isFerrersArray_iff_exists_ferrersMatrix {F : Finset (Fin m × Fin n)} :
    IsFerrersArray F ↔
      ∃ c : Fin n → ℕ, Antitone c ∧ ∀ i : Fin m, ∀ j : Fin n,
        (i, j) ∈ F ↔ Matrix.ferrersMatrix m c i j = 1 := by
  constructor
  · rintro ⟨U, hUanti, hU⟩
    refine ⟨Matrix.conjugateTuple n U, Matrix.antitone_conjugateTuple n U, fun i j ↦ ?_⟩
    rw [hU i j, Matrix.ferrersMatrix_apply]
    split_ifs with h
    · simpa [h] using (lt_conjugateTuple_iff_of_antitone hUanti i j).mp h
    · simpa using mt (lt_conjugateTuple_iff_of_antitone hUanti i j).mpr h
  · rintro ⟨c, hcanti, hc⟩
    refine ⟨Matrix.conjugateTuple m c, Matrix.antitone_conjugateTuple m c, fun i j ↦ ?_⟩
    rw [hc i j, Matrix.ferrersMatrix_apply]
    split_ifs with h
    · simpa [h] using (lt_conjugateTuple_iff_of_antitone hcanti j i).mpr h
    · simpa using mt (lt_conjugateTuple_iff_of_antitone hcanti j i).mp h

private lemma isPolyomino_transpose_iff (A : Matrix (Fin m) (Fin n) ℕ) :
    IsPolyomino Aᵀ ↔ IsPolyomino A := by
  have h1 : ∀ {k l : ℕ} (B : Matrix (Fin k) (Fin l) ℕ),
      IsRookConnected B → IsRookConnected Bᵀ := fun B ⟨hzo, ⟨hr, hc⟩, hconn⟩ ↦
    ⟨fun j i ↦ hzo i j, ⟨fun j ↦ by simpa using hc j, fun i ↦ by simpa using hr i⟩,
      fun p q hp hq ↦ (hconn (p.2, p.1) (q.2, q.1) hp hq).rec
        (motive := fun y _ ↦ Relation.ReflTransGen (rookAdj Bᵀ) p (y.2, y.1))
        Relation.ReflTransGen.refl
        fun _ hs ih ↦ ih.tail ⟨hs.1, hs.2.1, hs.2.2.elim Or.inr Or.inl⟩⟩
  rw [isPolyomino_iff, isPolyomino_iff, isConvex_transpose_iff]
  exact and_congr Iff.rfl ⟨fun h ↦ by simpa using h1 Aᵀ h, h1 A⟩

/-- In any polyomino `A`, `inDiagram A` is downward closed in both coordinates. -/
theorem polyomino_inDiagram_downward {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsPolyomino A)
    {i' i : Fin m} {j' j : Fin n} (hi : i' ≤ i) (hj : j' ≤ j) (hp : inDiagram A (i, j)) :
    inDiagram A (i', j') := by
  have hno_nw : ∀ x : Fin m, ∀ y : Fin n, x ≤ i → y ≤ j → A x y ≠ 1 := fun x y hx hy hxy1 ↦ by
    have hrow : 0 < A.rowSum i := hA.2.2.1.1 i
    rw [rowSum_eq_card_filter hA.1.isZeroOneValued, Finset.card_pos] at hrow
    obtain ⟨a, ha⟩ := hrow; simp only [mem_filter, mem_univ, true_and] at ha
    obtain ⟨u, v, huv, hu, hnv⟩ := exists_exit_of_rookPath
      (fun q : Fin m × Fin n ↦ q.1 ≤ i ∧ q.2 ≤ j)
      (hA.2.2.2 (x, y) (i, a) hxy1 ha) ⟨hx, hy⟩ (fun h ↦ hp.1 a h.2 ha)
    rcases huv.2.2 with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
    · have hgt : j < v.2 := by by_contra hle; exact hnv ⟨hr ▸ hu.1, not_lt.mp hle⟩
      exact hp.2 u.1 hu.1 ((Fin.ext (by have := hu.2; have := hgt; omega) : u.2 = j) ▸ huv.1)
    · exact hnv ⟨hr ▸ hu.1, le_trans (Fin.le_def.mpr (by omega)) hu.2⟩
    · have hgt : i < v.1 := by by_contra hle; exact hnv ⟨not_lt.mp hle, hc ▸ hu.2⟩
      exact hp.1 u.2 hu.2 ((Fin.ext (by have := hu.1; have := hgt; omega) : u.1 = i) ▸ huv.1)
    · exact hnv ⟨le_trans (Fin.le_def.mpr (by omega)) hu.1, hc ▸ hu.2⟩
  exact ⟨fun _ hj'' ↦ hno_nw i' _ hi (hj''.trans hj),
    fun _ hi'' ↦ hno_nw _ j' (hi''.trans hi) hj⟩

/-- In any polyomino `A`, a right-adjacent boundary cell of `A.diagram` holds `1`. -/
theorem polyomino_eq_one_right_of_inDiagram {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsPolyomino A)
    {i : Fin m} {j : Fin n} (hp : inDiagram A (i, j))
    (hj : j.1 + 1 < n) (hn : ¬ inDiagram A (i, ⟨j.1 + 1, hj⟩)) :
    A i ⟨j.1 + 1, hj⟩ = 1 := by
  let j1 : Fin n := ⟨j.1 + 1, hj⟩; by_contra hnot1
  have hrow0 : ∀ y ≤ j1, A i y ≠ 1 := fun y hy hy1 ↦ (Nat.lt_or_eq_of_le (Fin.le_def.mp hy)).elim
    (fun h ↦ hp.1 y (Fin.le_def.mpr (Nat.lt_succ_iff.mp h)) hy1)
    (fun h ↦ by rw [(Fin.ext h : y = j1)] at hy1; exact hnot1 hy1)
  obtain ⟨i', hi'lt, hi'1⟩ : ∃ i' : Fin m, i' < i ∧ A i' j1 = 1 := by
    rw [inDiagram_iff] at hn; push Not at hn; rcases hn hrow0 with ⟨i', hi', hi1⟩
    exact ⟨i', lt_of_le_of_ne hi' fun h ↦ hnot1 (h ▸ hi1), hi1⟩
  have hcolj : 0 < A.colSum j := hA.2.2.1.2 j
  rw [colSum_eq_card_filter hA.1.isZeroOneValued, Finset.card_pos] at hcolj
  obtain ⟨i'', hi''⟩ := hcolj; simp only [mem_filter, mem_univ, true_and] at hi''
  have hi''_gt : i < i'' := by by_contra hle; exact hp.2 i'' (not_lt.mp hle) hi''
  obtain ⟨u, v, huv, hu, hnv⟩ := exists_exit_of_rookPath
    (fun q : Fin m × Fin n ↦ i < q.1 ∧ q.2 ≤ j)
    (hA.2.2.2 (i'', j) (i', j1) hi'' hi'1) ⟨hi''_gt, le_rfl⟩ (fun h ↦ lt_asymm hi'lt h.1)
  rcases huv.2.2 with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
  · have hv_gt : j < v.2 := by by_contra hle; exact hnv ⟨hr ▸ hu.1, not_lt.mp hle⟩
    exact hnot1 (hA.left.col_eq_one_of_le_of_le j1 hi'lt.le (hr ▸ hu.1).le hi'1
      ((Fin.ext (by have := hu.2; have := hv_gt; dsimp [j1]; omega) : v.2 = j1) ▸ huv.2.1))
  · exact hnv ⟨hr ▸ hu.1, le_trans (Fin.le_def.mpr (by omega)) hu.2⟩
  · exact hnv ⟨lt_of_lt_of_le hu.1 (Fin.le_def.mpr (by omega)), hc ▸ hu.2⟩
  · have hv_le : v.1 ≤ i := by by_contra hgt; exact hnv ⟨not_le.mp hgt, hc ▸ hu.2⟩
    exact hrow0 v.2 (Fin.le_def.mpr (by have := hc ▸ hu.2; dsimp [j1]; omega))
      ((Fin.ext (by have := hu.1; have := hv_le; omega) : v.1 = i) ▸ huv.2.1)

/-- In any polyomino `A`, a bottom-adjacent boundary cell of `A.diagram` holds `1`. -/
theorem polyomino_eq_one_below_of_inDiagram {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsPolyomino A)
    {i : Fin m} {j : Fin n} (hp : inDiagram A (i, j))
    (hi : i.1 + 1 < m) (hn : ¬ inDiagram A (⟨i.1 + 1, hi⟩, j)) : A ⟨i.1 + 1, hi⟩ j = 1 := by
  have hdT : ∀ p : Fin m × Fin n, inDiagram Aᵀ (p.2, p.1) ↔ inDiagram A p := fun p ↦ by
    simp only [inDiagram_iff, Matrix.transpose_apply]; exact and_comm
  exact polyomino_eq_one_right_of_inDiagram ((isPolyomino_transpose_iff A).mpr hA)
    ((hdT (i, j)).mpr hp) hi (fun h ↦ hn ((hdT _).mp h))

/-- **Theorem (`\ref{lem:epi}`, part 1):** For any polyomino `A`, `diagram A` is a Ferrers array. -/
theorem polyomino_diagram_isFerrersArray {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsPolyomino A) :
    IsFerrersArray (diagram A) := by
  let U : Fin m → ℕ := fun i ↦ (univ.filter fun j : Fin n ↦ inDiagram A (i, j)).card
  refine ⟨U, fun i₁ i₂ hle ↦ card_le_card fun j hj ↦ ?_, fun i j ↦ ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact polyomino_inDiagram_downward hA hle le_rfl hj
  · rw [mem_diagram_iff]; refine ⟨fun hij ↦ ?_, fun hjU ↦ ?_⟩
    · have hle := card_le_card (s := Finset.Iic j)
        (t := univ.filter fun j' : Fin n ↦ inDiagram A (i, j')) fun j' hj' ↦ by
          simp only [Finset.mem_Iic, mem_filter, mem_univ, true_and] at hj' ⊢
          exact polyomino_inDiagram_downward hA le_rfl hj' hij
      rwa [Fin.card_Iic] at hle
    · by_contra hnot
      have hle := card_le_card (s := univ.filter fun j' : Fin n ↦ inDiagram A (i, j'))
        (t := Finset.Iio j) fun j' hj' ↦ by
          simp only [mem_filter, mem_univ, true_and, Finset.mem_Iio] at hj' ⊢
          by_contra hle; exact hnot (polyomino_inDiagram_downward hA le_rfl (not_lt.mp hle) hj')
      rw [Fin.card_Iio] at hle; exact absurd hjU (not_lt.mpr hle)

/-- **Theorem (`\ref{lem:epi}`, part 2):** Every entry in `rankedEssentialSet A` has rank `0`. -/
theorem polyomino_rankedEssentialSet_eq_zero {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsPolyomino A)
    {t : Fin m × Fin n × ℕ} (ht : t ∈ rankedEssentialSet A) : t.2.2 = 0 := by
  rw [mem_rankedEssentialSet_iff] at ht
  rw [ht.2, nwRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q _ ⟨hq1, hq2, hqA⟩; exact (polyomino_inDiagram_downward hA hq1 hq2 ht.1.1).1 q.2 le_rfl hqA

/-- **Theorem (`\ref{lem:epi}`, ranked membership):** `(i, j, rk) ∈ rankedEssentialSet A` iff
`(i, j) ∈ essentialSet A` and `rk = 0`. -/
theorem polyomino_mem_rankedEssentialSet_iff {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsPolyomino A)
    {t : Fin m × Fin n × ℕ} :
    t ∈ rankedEssentialSet A ↔ inEssentialSet A (t.1, t.2.1) ∧ t.2.2 = 0 :=
  ⟨fun ht ↦ ⟨(mem_rankedEssentialSet_iff.mp ht).1, polyomino_rankedEssentialSet_eq_zero hA ht⟩,
    fun ⟨he, h0⟩ ↦ mem_rankedEssentialSet_iff.mpr ⟨he, h0.trans
      (polyomino_rankedEssentialSet_eq_zero hA (mem_rankedEssentialSet_iff
        (t := (t.1, t.2.1, nwRank A (t.1, t.2.1))).mpr ⟨he, rfl⟩)).symm⟩⟩

/-- **Theorem (`\ref{lem:epi}`, part 3):** A polyomino `A ∈ C_{m,n}(R, S)` is uniquely determined
by its ranked essential set. -/
theorem polyomino_unique_of_rankedEssentialSet {R : Fin m → ℕ} {S : Fin n → ℕ}
    {A B : Matrix (Fin m) (Fin n) ℕ} (hAP : IsPolyomino A) (hBP : IsPolyomino B)
    (hA : A ∈ convexClass R S) (hB : B ∈ convexClass R S)
    (hE : rankedEssentialSet A = rankedEssentialSet B) : A = B :=
  rankedEssentialSet_injOn_convexClass R S ⟨hAP.1, hA.2⟩ ⟨hBP.1, hB.2⟩ hE

/-- **Corollary (`\ref{cor:new}`):** The ranked essential set is an epitope for polyominoes in
$\mathcal{A}(R, S)$. -/
theorem polyomino_rankedEssentialSet_epitope {R : Fin m → ℕ} {S : Fin n → ℕ}
    {A B : Matrix (Fin m) (Fin n) ℕ} (hAP : IsPolyomino A) (hBP : IsPolyomino B)
    (hA : A ∈ zeroOneClass R S) (hB : B ∈ zeroOneClass R S)
    (hE : rankedEssentialSet A = rankedEssentialSet B) : A = B :=
  rankedEssentialSet_injOn_convexClass R S ⟨hAP.1, hA.2⟩ ⟨hBP.1, hB.2⟩ hE

/-- **Corollary (`\ref{cor:new2}`):** For a polyomino `A` with `m > 0` and `n > 0`, `essentialSet A`
is empty iff `A` has an SE-source. -/
theorem polyomino_essentialSet_eq_empty_iff_isSESource {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsPolyomino A) (hm : 0 < m) (hn : 0 < n) :
    essentialSet A = ∅ ↔ ∃ s : Fin m × Fin n, IsSESource A s := by
  constructor
  · intro hemp
    have h00_diag : ¬ inDiagram A (⟨0, hm⟩, ⟨0, hn⟩) := fun hdiag ↦ by
      obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (diagram A) (fun p ↦ p.1.1 + p.2.1)
        ⟨_, mem_diagram_iff.mpr hdiag⟩
      have hu_ess : u ∈ essentialSet A := mem_essentialSet_iff.mpr ⟨mem_diagram_iff.mp hu,
        fun _ h ↦ by have := hmax _ (mem_diagram_iff.mpr h); dsimp at this; omega,
        fun _ h ↦ by have := hmax _ (mem_diagram_iff.mpr h); dsimp at this; omega⟩
      rw [hemp] at hu_ess; simp at hu_ess
    have h00_1 : A ⟨0, hm⟩ ⟨0, hn⟩ = 1 := by
      by_contra hne; exact h00_diag ⟨fun j' hj' ↦
        (Fin.ext (Nat.eq_zero_of_le_zero hj') : j' = ⟨0, hn⟩) ▸ hne,
        fun i' hi' ↦ (Fin.ext (Nat.eq_zero_of_le_zero hi') : i' = ⟨0, hm⟩) ▸ hne⟩
    exact ⟨(⟨0, hm⟩, ⟨0, hn⟩), polyomino_isSESource_of_zero_zero_eq_one hA hm hn h00_1⟩
  · rintro ⟨⟨s1, s2⟩, hs⟩
    have hs00 := hs.eq_zero_zero_of_hasNoZeroLines hA.1.isZeroOneValued hA.2.2.1
    have h00 : A ⟨0, hm⟩ ⟨0, hn⟩ = 1 :=
      (Fin.ext hs00.1 : s1 = ⟨0, hm⟩) ▸ (Fin.ext hs00.2 : s2 = ⟨0, hn⟩) ▸ hs.1
    rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
    exact (polyomino_inDiagram_downward hA (Fin.le_def.mpr (Nat.zero_le _))
      (Fin.le_def.mpr (Nat.zero_le _)) (mem_essentialSet_iff.mp hp).1).1 ⟨0, hn⟩ le_rfl h00

end Papers.arxiv_2101_04148
