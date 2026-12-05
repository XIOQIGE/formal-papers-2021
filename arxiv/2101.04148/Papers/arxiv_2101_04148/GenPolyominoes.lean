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
public import Papers.arxiv_2101_04148.Polyominoes
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Generalized Polyominoes, Block Replacement, and Diagrams

Formalizes generalized polyominoes, block replacement, the L345 structure theorem, and examples
from Sections 1–2 of Brualdi and Dahl (`arXiv:2101.04148v1`) under standard Lean axioms.

## Source correspondence & formalization notes

Corresponds to `main.tex` (`arXiv:2101.04148v1`), L115–135,
L250, L282–285, and L314–389. Formalization notes:
* L250 describes `exConvex0A2` as a directed polyomino "with a NW-source and a SW-source"; as
  a minor directional slip, `exConvex0A2 5 6 = 0`, so `¬ ∃ s, IsNWSource exConvex0A2 s`, and
  its sources are NE at `(5, 0)` and SW at `(0, 6)` (0-based).
* L351 defines `A_3 = [[1, 1, 1], [0, 1, 1]]`, whereas the `(2, 0)` block of `P(A_1, A_2, A_3)`
  (L361–362) and its diagram (L384–385) use the vertically reflected `flipRows exGenPolyA3`
  (a minor typographical slip differing at `(6, 0)`).
-/

public section

namespace Papers.arxiv_2101_04148

open Finset
open scoped Matrix

variable {m n : ℕ}

/-! ### 0. Convexity, line-support, and rookwise connectivity helpers -/

private lemma isConvex_of_intervalBounds {A : Matrix (Fin m) (Fin n) ℕ}
    (rLo rHi : Fin m → ℕ) (cLo cHi : Fin n → ℕ)
    (hr : ∀ i j, A i j = 1 ↔ rLo i ≤ j.1 ∧ j.1 ≤ rHi i)
    (hc : ∀ i j, A i j = 1 ↔ cLo j ≤ i.1 ∧ i.1 ≤ cHi j) (hzo : A.IsZeroOneValued) :
    IsConvex A :=
  isConvex_mk hzo
    (fun _ _ _ _ h12 h23 h1 h3 ↦ (hr _ _).mpr
      ⟨le_trans ((hr _ _).mp h1).1 h12, le_trans h23 ((hr _ _).mp h3).2⟩)
    (fun _ _ _ _ h12 h23 h1 h3 ↦ (hc _ _).mpr
      ⟨le_trans ((hc _ _).mp h1).1 h12, le_trans h23 ((hc _ _).mp h3).2⟩)

private lemma exists_one_in_row {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hno : HasNoZeroLines A) (i : Fin m) : ∃ j : Fin n, A i j = 1 :=
  let h := Finset.card_pos.mp ((rowSum_eq_card_filter hzo i).symm ▸ hno.1 i)
  ⟨h.choose, (mem_filter.mp h.choose_spec).2⟩

private lemma exists_one_in_col {A : Matrix (Fin m) (Fin n) ℕ} (hzo : A.IsZeroOneValued)
    (hno : HasNoZeroLines A) (j : Fin n) : ∃ i : Fin m, A i j = 1 :=
  exists_one_in_row (A := Aᵀ) (fun r c ↦ hzo c r) ⟨hno.2, hno.1⟩ j

private lemma rookPath_symm {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : Relation.ReflTransGen (rookAdj A) p q) : Relation.ReflTransGen (rookAdj A) q p :=
  h.rec .refl fun _ hs ih ↦ .head (rookAdj_symm hs) ih

private lemma rookPath_transpose {A : Matrix (Fin m) (Fin n) ℕ} {p q : Fin m × Fin n}
    (h : Relation.ReflTransGen (rookAdj Aᵀ) (p.2, p.1) (q.2, q.1)) :
    Relation.ReflTransGen (rookAdj A) p q :=
  h.rec (motive := fun y _ ↦ Relation.ReflTransGen (rookAdj A) p (y.2, y.1))
    .refl fun _ hs ih ↦ ih.tail ⟨hs.1, hs.2.1, hs.2.2.elim Or.inr Or.inl⟩

private lemma exists_exit_of_rookPath_prefix {A : Matrix (Fin m) (Fin n) ℕ}
    (S : Fin m × Fin n → Prop) {a b : Fin m × Fin n}
    (hpath : Relation.ReflTransGen (rookAdj A) a b) (ha : S a) (hb : ¬ S b) :
    ∃ u v, Relation.ReflTransGen (rookAdj A) a u ∧ rookAdj A u v ∧ S u ∧ ¬ S v := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd ha hb
  | @head x y hxy _ ih =>
    exact (em (S y)).elim
      (fun hy ↦ let ⟨u, v, hxu, huv, hu, hnv⟩ := ih hy; ⟨u, v, .head hxy hxu, huv, hu, hnv⟩)
      fun hny ↦ ⟨x, y, .refl, hxy, ha, hny⟩

private lemma rookReach_of_same_row {A : Matrix (Fin m) (Fin n) ℕ} (hrc : IsRowConvex A)
    {i : Fin m} {j₁ j₂ : Fin n} (h1 : A i j₁ = 1) (h2 : A i j₂ = 1) :
    Relation.ReflTransGen (rookAdj A) (i, j₁) (i, j₂) := by
  suffices ∀ a b : Fin n, a ≤ b → A i a = 1 → A i b = 1 →
      Relation.ReflTransGen (rookAdj A) (i, a) (i, b) from
    (le_total j₁ j₂).elim (this j₁ j₂ · h1 h2) fun h ↦ rookPath_symm (this j₂ j₁ h h2 h1)
  intro a b hab ha hb; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction d generalizing a with
  | zero => exact (Fin.ext (by omega) : a = b) ▸ .refl
  | succ d ih =>
    let a' : Fin n := ⟨a.1 + 1, by have := b.2; omega⟩
    have ha' := hrc.eq_one_of_le_of_le i (j₁ := a) (j₂ := a') (j₃ := b)
      (Fin.le_def.mpr (by dsimp [a']; omega)) (Fin.le_def.mpr (by dsimp [a']; omega)) ha hb
    exact .head (⟨ha, ha', .inl ⟨rfl, .inl (by dsimp [a'])⟩⟩ : rookAdj A (i, a) (i, a'))
      (ih a' (Fin.le_def.mpr (by dsimp [a']; omega)) ha' (by dsimp [a']; omega))

private lemma rookReach_of_same_col {A : Matrix (Fin m) (Fin n) ℕ} (hcc : IsColConvex A)
    {i₁ i₂ : Fin m} {j : Fin n} (h1 : A i₁ j = 1) (h2 : A i₂ j = 1) :
    Relation.ReflTransGen (rookAdj A) (i₁, j) (i₂, j) :=
  rookPath_transpose (rookReach_of_same_row ((isRowConvex_transpose_iff A).mpr hcc) h1 h2)

private lemma isPolyomino_of_two_spine_cols {A : Matrix (Fin m) (Fin n) ℕ} (hconv : IsConvex A)
    (hno : HasNoZeroLines A) {i₁ : Fin m} {j₀ j₁ : Fin n} (h0 : A i₁ j₀ = 1)
    (h1 : A i₁ j₁ = 1) (hcov : ∀ i : Fin m, A i j₀ = 1 ∨ A i j₁ = 1) : IsPolyomino A := by
  have hto : ∀ p : Fin m × Fin n, A p.1 p.2 = 1 →
      Relation.ReflTransGen (rookAdj A) p (i₁, j₀) := fun ⟨i, j⟩ hp ↦ (hcov i).elim
    (fun hi0 ↦ (rookReach_of_same_row hconv.1 hp hi0).trans
      (rookReach_of_same_col hconv.2 hi0 h0))
    fun hi1 ↦ ((rookReach_of_same_row hconv.1 hp hi1).trans
      (rookReach_of_same_col hconv.2 hi1 h1)).trans (rookReach_of_same_row hconv.1 h1 h0)
  exact ⟨hconv, hconv.isZeroOneValued, hno,
    fun _ _ hp hq ↦ (hto _ hp).trans (rookPath_symm (hto _ hq))⟩

/-! ### 1. Examples `\ref{ex:convex0}`, `\ref{ex:convex2}`, and `\ref{ex:convex1}` -/

/-- First `6 × 7` convex matrix `A₁` of Example `\ref{ex:convex0}`. -/
@[expose] def exConvex0A1 : Matrix (Fin 6) (Fin 7) ℕ := Matrix.of
  ![![0, 1, 1, 1, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0]]
lemma exConvex0A1_def : exConvex0A1 = Matrix.of
    ![![0, 1, 1, 1, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0]] := rfl

/-- Row and column sums of `exConvex0A1`. -/
theorem exConvex0A1_lineSums :
    exConvex0A1.rowSum = ![4, 1, 1, 2, 1, 1] ∧ exConvex0A1.colSum = ![2, 1, 3, 1, 1, 1, 1] :=
  ⟨funext fun i ↦ by fin_cases i <;> decide, funext fun j ↦ by fin_cases j <;> decide⟩

/-- `exConvex0A1` is a generalized polyomino. -/
theorem exConvex0A1_isGenPolyomino : IsGenPolyomino exConvex0A1 :=
  ⟨isConvex_of_intervalBounds ![1, 2, 2, 5, 0, 0] ![4, 2, 2, 6, 0, 0]
      ![4, 0, 0, 0, 0, 3, 3] ![5, 0, 2, 0, 0, 3, 3]
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide) (by decide), by decide⟩

/-- `exConvex0A1` is not rookwise connected. -/
theorem exConvex0A1_not_isRookConnected : ¬ IsRookConnected exConvex0A1 := fun hconn ↦ by
  obtain ⟨u, v, _, huv, hu, hnv⟩ := exists_exit_of_rookPath_prefix
    (fun p : Fin 6 × Fin 7 ↦ 4 ≤ p.1.1) (hconn.2.2 (⟨4, by decide⟩, ⟨0, by decide⟩)
      (⟨0, by decide⟩, ⟨1, by decide⟩) (by decide) (by decide)) (by decide) (by decide)
  rcases huv.2.2 with ⟨hr, _⟩ | ⟨hc, hr | hr⟩
  · exact hnv (hr ▸ hu)
  · exact hnv (by omega)
  · exact (by decide : ∀ j : Fin 7, ¬ (exConvex0A1 4 j = 1 ∧ exConvex0A1 3 j = 1)) u.2
      ⟨(Fin.ext (by dsimp at hu ⊢; omega) : u.1 = 4) ▸ huv.1,
       (Fin.ext (by dsimp at hu ⊢; omega) : v.1 = 3) ▸ hc ▸ huv.2.1⟩

/-- `exConvex0A1` is not directed. -/
theorem exConvex0A1_not_isDirected : ¬ IsDirected exConvex0A1 := fun hdir ↦
  exConvex0A1_not_isRookConnected (hdir.isRookConnected
    exConvex0A1_isGenPolyomino.1.isZeroOneValued exConvex0A1_isGenPolyomino.2)

/-- Second `6 × 7` convex matrix `A₂` of Example `\ref{ex:convex0}`. -/
@[expose] def exConvex0A2 : Matrix (Fin 6) (Fin 7) ℕ := Matrix.of
  ![![0, 0, 1, 1, 1, 1, 1], ![0, 0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0],
    ![0, 1, 1, 1, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0]]
lemma exConvex0A2_def : exConvex0A2 = Matrix.of
    ![![0, 0, 1, 1, 1, 1, 1], ![0, 0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0],
      ![0, 1, 1, 1, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0]] := rfl

/-- Row and column sums of `exConvex0A2`. -/
theorem exConvex0A2_lineSums :
    exConvex0A2.rowSum = ![5, 2, 2, 3, 3, 1] ∧ exConvex0A2.colSum = ![2, 2, 5, 4, 1, 1, 1] :=
  ⟨funext fun i ↦ by fin_cases i <;> decide, funext fun j ↦ by fin_cases j <;> decide⟩

/-- `exConvex0A2` is a polyomino. -/
theorem exConvex0A2_isPolyomino : IsPolyomino exConvex0A2 :=
  isPolyomino_of_two_spine_cols
    (isConvex_of_intervalBounds ![2, 2, 2, 1, 0, 0] ![6, 3, 3, 3, 2, 0]
      ![4, 3, 0, 0, 0, 0, 0] ![5, 4, 4, 3, 0, 0, 0]
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide) (by decide))
    (by decide) (i₁ := 4) (j₀ := 2) (j₁ := 0) (by decide) (by decide)
    (fun i ↦ by fin_cases i <;> decide)

/-- `(5, 0)` (1-based `(6, 1)`) is an NE-source of `exConvex0A2`. -/
theorem exConvex0A2_isNESource : IsNESource exConvex0A2 (⟨5, by decide⟩, ⟨0, by decide⟩) :=
  polyomino_isNESource_of_last_zero_eq_one exConvex0A2_isPolyomino
    (by decide) (by decide) (by decide)

/-- `(0, 6)` (1-based `(1, 7)`) is an SW-source of `exConvex0A2`. -/
theorem exConvex0A2_isSWSource : IsSWSource exConvex0A2 (⟨0, by decide⟩, ⟨6, by decide⟩) :=
  polyomino_isSWSource_of_zero_last_eq_one exConvex0A2_isPolyomino
    (by decide) (by decide) (by decide)

/-- `exConvex0A2` is directed (`\ref{ex:convex0}`). -/
theorem exConvex0A2_isDirected : IsDirected exConvex0A2 :=
  ⟨_, Or.inr (Or.inl exConvex0A2_isSWSource)⟩

/-- `exConvex0A2` has no NW-source (`exConvex0A2 5 6 = 0`, clarifying the minor directional
slip describing `exConvex0A2` as having an NW-source rather than an NE-source). -/
theorem exConvex0A2_not_exists_isNWSource : ¬ ∃ s : Fin 6 × Fin 7, IsNWSource exConvex0A2 s := by
  rintro ⟨s, hs⟩
  have hc := hs.eq_corner_of_hasNoZeroLines exConvex0A2_isPolyomino.1.isZeroOneValued
    exConvex0A2_isPolyomino.2.2.1
  rw [(Prod.ext (Fin.ext hc.1) (Fin.ext hc.2) : s = (⟨5, by decide⟩, ⟨6, by decide⟩))] at hs
  exact absurd (by simpa [flipBoth_apply] using hs.1) (by decide : exConvex0A2 5 6 ≠ 1)

/-- Ferrers-array diagram of `exConvex0A2` (`\ref{ex:convex2}`, `\ref{ex:convex1}`). -/
theorem exConvex0A2_diagram : diagram exConvex0A2 =
    univ.filter (fun p : Fin 6 × Fin 7 ↦ p.2.1 < ![2, 2, 2, 1, 0, 0] p.1) := by
  ext ⟨i, j⟩; simp only [mem_diagram_iff, mem_filter, mem_univ, true_and]
  fin_cases i <;> fin_cases j <;> decide

/-- The diagram of `exConvex0A2` is a Ferrers array (`\ref{ex:convex1}`). -/
theorem exConvex0A2_diagram_isFerrersArray : IsFerrersArray (diagram exConvex0A2) :=
  polyomino_diagram_isFerrersArray exConvex0A2_isPolyomino

/-- Ranked essential set of `exConvex0A2` (`\ref{ex:convex2}`). -/
theorem exConvex0A2_rankedEssentialSet : rankedEssentialSet exConvex0A2 =
    {(⟨2, by decide⟩, ⟨1, by decide⟩, 0), (⟨3, by decide⟩, ⟨0, by decide⟩, 0)} := by decide

/-- Any convex matrix in $\mathcal{C}(R, S)$ with the same ranked essential set as
`exConvex0A2` equals `exConvex0A2` (`\ref{ex:convex2}`). -/
theorem exConvex0A2_unique_of_rankedEssentialSet {B : Matrix (Fin 6) (Fin 7) ℕ}
    (hB : B ∈ convexClass exConvex0A2.rowSum exConvex0A2.colSum)
    (hE : rankedEssentialSet B = rankedEssentialSet exConvex0A2) : B = exConvex0A2 :=
  rankedEssentialSet_injOn_convexClass exConvex0A2.rowSum exConvex0A2.colSum
    hB ⟨exConvex0A2_isPolyomino.1, rfl, rfl⟩ hE

/-- Reconstruction recovers `exConvex0A2` (`\ref{ex:convex1}`). -/
theorem reconstructFromRankedEss_exConvex0A2 : reconstructFromRankedEss
    exConvex0A2.rowSum exConvex0A2.colSum (rankedEssentialSet exConvex0A2) = some exConvex0A2 :=
  reconstructFromRankedEss_eq exConvex0A2_isPolyomino.1

/-! ### 2. Generalized polyomino block replacement and `\ref{lem:diagram}` -/

private lemma sum_fin_lt_eq_sum_Iio {k : ℕ} (f : Fin k → ℕ) (b : Fin k) :
    ∑ r : Fin b.1, f (Fin.castLE b.2.le r) = ∑ r ∈ Finset.Iio b, f r :=
  Finset.sum_bij (fun r _ ↦ Fin.castLE b.2.le r) (fun r _ ↦ by simp [Fin.lt_def, r.2])
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun r hr ↦ ⟨⟨r.1, Fin.lt_def.mp (mem_Iio.mp hr)⟩, mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma finSigmaFinEquiv_le_iff {k : ℕ} {sz : Fin k → ℕ} {b₁ b₂ : Fin k}
    {i₁ : Fin (sz b₁)} {i₂ : Fin (sz b₂)} :
    finSigmaFinEquiv ⟨b₁, i₁⟩ ≤ finSigmaFinEquiv ⟨b₂, i₂⟩ ↔
      b₁ < b₂ ∨ ∃ h : b₁ = b₂, h ▸ i₁ ≤ i₂ := by
  have hlt : ∀ {a b : Fin k} {x : Fin (sz a)} {y : Fin (sz b)}, a < b →
      finSigmaFinEquiv ⟨a, x⟩ < finSigmaFinEquiv ⟨b, y⟩ := fun {a b} x y hab ↦ by
    rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, sum_fin_lt_eq_sum_Iio,
      sum_fin_lt_eq_sum_Iio]
    have hle : ∑ r ∈ Finset.Iio a, sz r + sz a ≤ ∑ r ∈ Finset.Iio b, sz r := by
      rw [add_comm, ← Finset.sum_insert (by simp)]
      exact Finset.sum_le_sum_of_subset fun z hz ↦ by
        simp only [mem_insert, mem_Iio] at hz ⊢; exact hz.elim (· ▸ hab) (·.trans hab)
    have := x.2; dsimp only; omega
  rcases lt_trichotomy b₁ b₂ with h | rfl | h
  · exact ⟨fun _ ↦ .inl h, fun _ ↦ (hlt h).le⟩
  · simp only [lt_self_iff_false, false_or, exists_true_left, Fin.le_def, finSigmaFinEquiv_apply]
    omega
  · exact ⟨fun hle ↦ absurd (hlt h) (not_lt.mpr hle), fun hc ↦ hc.elim
      (fun hlt' ↦ absurd hlt' (lt_asymm h)) fun ⟨h', _⟩ ↦ absurd h' h.ne'⟩

section BlockReplacement

variable {k : ℕ} (σ : Equiv.Perm (Fin k)) (rowSize colSize : Fin k → ℕ)
  (blocks : ∀ b : Fin k, Matrix (Fin (rowSize b)) (Fin (colSize (σ b))) ℕ)

/-- Block-replacement matrix $P(A_1, \dots, A_k)$ placing `blocks b` at `(b, σ b)` and
`0` elsewhere. -/
@[expose] def genPolyominoOfBlocks :
    Matrix (Σ b : Fin k, Fin (rowSize b)) (Σ c : Fin k, Fin (colSize c)) ℕ :=
  Matrix.of fun ⟨b, i⟩ ⟨c, j⟩ ↦ if h : c = σ b then blocks b i (h ▸ j) else 0
lemma genPolyominoOfBlocks_def : genPolyominoOfBlocks σ rowSize colSize blocks =
    Matrix.of fun ⟨b, i⟩ ⟨c, j⟩ ↦ if h : c = σ b then blocks b i (h ▸ j) else 0 := rfl
@[simp, grind =] lemma genPolyominoOfBlocks_apply_same (b : Fin k) (i : Fin (rowSize b))
    (j : Fin (colSize (σ b))) : genPolyominoOfBlocks σ rowSize colSize blocks ⟨b, i⟩ ⟨σ b, j⟩ =
      blocks b i j := by simp [genPolyominoOfBlocks_def]
@[simp, grind =] lemma genPolyominoOfBlocks_apply_ne {b c : Fin k} (hbc : c ≠ σ b)
    (i : Fin (rowSize b)) (j : Fin (colSize c)) :
    genPolyominoOfBlocks σ rowSize colSize blocks ⟨b, i⟩ ⟨c, j⟩ = 0 := by
  simp [genPolyominoOfBlocks_def, hbc]

/-- **Lemma (`\ref{lem:diagram}`):** Diagram characterization of `genPolyominoOfBlocks`. -/
theorem diagram_genPolyominoOfBlocks (hzo : ∀ b, (blocks b).IsZeroOneValued)
    (hno : ∀ b, HasNoZeroLines (blocks b)) (b c : Fin k) (i : Fin (rowSize b))
    (j : Fin (colSize c)) :
    ((∀ c' j', (c' < c ∨ ∃ h : c' = c, h ▸ j' ≤ j) →
        genPolyominoOfBlocks σ rowSize colSize blocks ⟨b, i⟩ ⟨c', j'⟩ ≠ 1) ∧
     (∀ b' i', (b' < b ∨ ∃ h : b' = b, h ▸ i' ≤ i) →
        genPolyominoOfBlocks σ rowSize colSize blocks ⟨b', i'⟩ ⟨c, j⟩ ≠ 1)) ↔
      (if h : c = σ b then inDiagram (blocks b) (i, h ▸ j)
        else inDiagram (σ.permMatrix ℕ) (b, c)) := by
  by_cases hcb : c = σ b
  · subst hcb; simp only [↓reduceDIte, inDiagram_iff]
    refine ⟨fun ⟨hw, hn⟩ ↦ ⟨fun j' hj' ↦ by simpa using hw (σ b) j' (.inr ⟨rfl, hj'⟩),
        fun i' hi' ↦ by simpa using hn b i' (.inr ⟨rfl, hi'⟩)⟩, fun ⟨hw, hn⟩ ↦
      ⟨fun c' j' hc' ↦
          hc'.elim (fun h ↦ by simp [h.ne]) fun ⟨h, hh⟩ ↦ by subst h; simpa using hw j' hh,
        fun b' i' hb' ↦ hb'.elim
          (fun h ↦ by simp [show σ b ≠ σ b' from fun he ↦ h.ne' (σ.injective he)])
          fun ⟨h, hh⟩ ↦ by subst h; simpa using hn i' hh⟩⟩
  · simp only [hcb, ↓reduceDIte, inDiagram_iff]
    have hperm : (∀ j' ≤ c, (σ.permMatrix ℕ) b j' ≠ 1) ∧
        (∀ i' ≤ b, (σ.permMatrix ℕ) i' c ≠ 1) ↔ c < σ b ∧ b < σ.symm c :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨not_le.mp fun h ↦ h1 _ h (by simp), not_le.mp fun h ↦ h2 _ h (by simp)⟩,
       fun ⟨h1, h2⟩ ↦ ⟨fun j' hj' hp ↦ by
          rw [Matrix.permMatrix_apply] at hp; split_ifs at hp with h
          exact absurd (h ▸ hj') (not_le.mpr h1), fun i' hi' hp ↦ by
          rw [Matrix.permMatrix_apply] at hp; split_ifs at hp with h
          exact absurd ((σ.symm_apply_eq.mpr h.symm) ▸ hi') (not_le.mpr h2)⟩⟩
    rw [hperm]; refine ⟨fun ⟨hw, hn⟩ ↦ ⟨?_, ?_⟩,
      fun ⟨hc_lt, hb_lt⟩ ↦ ⟨fun c' j' hc' ↦ ?_, fun b' i' hb' ↦ ?_⟩⟩
    · by_contra hle; obtain ⟨j₀, hj₀⟩ := exists_one_in_row (hzo b) (hno b) i
      exact absurd hj₀
        (by simpa using hw (σ b) j₀ (.inl (lt_of_le_of_ne (not_lt.mp hle) (Ne.symm hcb))))
    · by_contra hle; obtain ⟨i₀, hi₀⟩ := exists_one_in_col (hzo (σ.symm c)) (hno (σ.symm c))
        ((σ.apply_symm_apply c).symm ▸ j)
      have h := hn (σ.symm c) i₀
        (.inl (lt_of_le_of_ne (not_lt.mp hle) fun h ↦ hcb (by simp [← h])))
      rw [show (⟨c, j⟩ : Σ x, Fin (colSize x)) =
          ⟨σ (σ.symm c), (σ.apply_symm_apply c).symm ▸ j⟩ from
        Sigma.ext (σ.apply_symm_apply c).symm (by simp), genPolyominoOfBlocks_apply_same] at h
      exact h hi₀
    · exact hc'.elim (fun h ↦ by simp [(h.trans hc_lt).ne]) fun ⟨h, _⟩ ↦ by subst h; simp [hcb]
    · exact hb'.elim (fun hlt ↦ by simp [show c ≠ σ b' from
        fun h ↦ absurd ((σ.symm_apply_eq.mpr h).symm ▸ hlt) (not_lt.mpr hb_lt.le)])
        fun ⟨h, _⟩ ↦ by subst h; simp [hcb]

/-- Linearized `Fin`-indexed matrix of `genPolyominoOfBlocks` via `finSigmaFinEquiv`. -/
@[expose] def genPolyominoMatrix : Matrix (Fin (∑ b, rowSize b)) (Fin (∑ c, colSize c)) ℕ :=
  Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv (genPolyominoOfBlocks σ rowSize colSize blocks)
lemma genPolyominoMatrix_def : genPolyominoMatrix σ rowSize colSize blocks = Matrix.reindex
    finSigmaFinEquiv finSigmaFinEquiv (genPolyominoOfBlocks σ rowSize colSize blocks) := rfl
lemma genPolyominoMatrix_apply (r : Fin (∑ b, rowSize b)) (c : Fin (∑ c, colSize c)) :
    genPolyominoMatrix σ rowSize colSize blocks r c = genPolyominoOfBlocks σ rowSize colSize
      blocks (finSigmaFinEquiv.symm r) (finSigmaFinEquiv.symm c) := rfl
@[simp, grind =] lemma genPolyominoMatrix_apply_same (b : Fin k) (i : Fin (rowSize b))
    (j : Fin (colSize (σ b))) : genPolyominoMatrix σ rowSize colSize blocks
      (finSigmaFinEquiv ⟨b, i⟩) (finSigmaFinEquiv ⟨σ b, j⟩) = blocks b i j := by
  simp [genPolyominoMatrix_apply]
@[simp, grind =] lemma genPolyominoMatrix_apply_ne {b c : Fin k} (hbc : c ≠ σ b)
    (i : Fin (rowSize b)) (j : Fin (colSize c)) : genPolyominoMatrix σ rowSize colSize blocks
      (finSigmaFinEquiv ⟨b, i⟩) (finSigmaFinEquiv ⟨c, j⟩) = 0 := by
  simp [genPolyominoMatrix_apply, hbc]

/-- **Lemma (`\ref{lem:diagram}`, `Fin`-indexed form):** `inDiagram` for `genPolyominoMatrix`. -/
theorem inDiagram_genPolyominoMatrix_iff (hzo : ∀ b, (blocks b).IsZeroOneValued)
    (hno : ∀ b, HasNoZeroLines (blocks b)) (b c : Fin k) (i : Fin (rowSize b))
    (j : Fin (colSize c)) :
    inDiagram (genPolyominoMatrix σ rowSize colSize blocks)
      (finSigmaFinEquiv ⟨b, i⟩, finSigmaFinEquiv ⟨c, j⟩) ↔
      (if h : c = σ b then inDiagram (blocks b) (i, h ▸ j)
        else inDiagram (σ.permMatrix ℕ) (b, c)) := by
  rw [inDiagram_iff, ← diagram_genPolyominoOfBlocks σ rowSize colSize blocks hzo hno b c i j]
  refine ⟨fun ⟨hw, hn⟩ ↦ ⟨fun c' j' hc' ↦ by
        simpa [genPolyominoMatrix_apply] using hw _ (finSigmaFinEquiv_le_iff.mpr hc'),
      fun b' i' hb' ↦ by
        simpa [genPolyominoMatrix_apply] using hn _ (finSigmaFinEquiv_le_iff.mpr hb')⟩,
    fun ⟨hw, hn⟩ ↦ ⟨fun cidx hle ↦ ?_, fun bidx hle ↦ ?_⟩⟩
  · obtain ⟨⟨c', j'⟩, rfl⟩ := finSigmaFinEquiv.surjective cidx
    simpa [genPolyominoMatrix_apply] using hw c' j' (finSigmaFinEquiv_le_iff.mp hle)
  · obtain ⟨⟨b', i'⟩, rfl⟩ := finSigmaFinEquiv.surjective bidx
    simpa [genPolyominoMatrix_apply] using hn b' i' (finSigmaFinEquiv_le_iff.mp hle)

end BlockReplacement

/-! ### 3. Structure theorem for generalized polyominoes (Section 2, L345) -/

private lemma eq_of_finSigma_between {k : ℕ} {sz : Fin k → ℕ} {b b' : Fin k}
    {i₁ i₃ : Fin (sz b)} {i₂ : Fin (sz b')}
    (h12 : finSigmaFinEquiv ⟨b, i₁⟩ ≤ finSigmaFinEquiv ⟨b', i₂⟩)
    (h23 : finSigmaFinEquiv ⟨b', i₂⟩ ≤ finSigmaFinEquiv ⟨b, i₃⟩) :
    ∃ h : b' = b, i₁ ≤ h ▸ i₂ ∧ h ▸ i₂ ≤ i₃ := by
  obtain rfl : b' = b := le_antisymm
    ((finSigmaFinEquiv_le_iff.mp h23).elim le_of_lt fun ⟨h, _⟩ ↦ h.le)
    ((finSigmaFinEquiv_le_iff.mp h12).elim le_of_lt fun ⟨h, _⟩ ↦ h.le)
  exact ⟨rfl, (finSigmaFinEquiv_le_iff.mp h12).elim (absurd · (lt_irrefl _)) (·.2),
    (finSigmaFinEquiv_le_iff.mp h23).elim (absurd · (lt_irrefl _)) (·.2)⟩

/-- **Structure theorem (L345, forward):** Block replacement of polyominoes gives a generalized
polyomino. -/
theorem isGenPolyomino_genPolyominoMatrix {k : ℕ} (σ : Equiv.Perm (Fin k))
    (rowSize colSize : Fin k → ℕ)
    (blocks : ∀ b : Fin k, Matrix (Fin (rowSize b)) (Fin (colSize (σ b))) ℕ)
    (hblocks : ∀ b : Fin k, IsPolyomino (blocks b)) :
    IsGenPolyomino (genPolyominoMatrix σ rowSize colSize blocks) := by
  let M := genPolyominoMatrix σ rowSize colSize blocks
  have hzo : M.IsZeroOneValued := fun r c ↦ by
    obtain ⟨⟨b, i⟩, rfl⟩ := finSigmaFinEquiv.surjective r
    obtain ⟨⟨d, j⟩, rfl⟩ := finSigmaFinEquiv.surjective c
    by_cases hdb : d = σ b
    · subst hdb; simpa [M] using (hblocks b).1.isZeroOneValued i j
    · simp [M, hdb]
  refine ⟨isConvex_mk hzo
    (fun r c₁ c₂ c₃ h12 h23 h1 h3 ↦ by
      obtain ⟨⟨b, i⟩, rfl⟩ := finSigmaFinEquiv.surjective r
      obtain ⟨⟨d₁, j₁⟩, rfl⟩ := finSigmaFinEquiv.surjective c₁
      obtain ⟨⟨d₂, j₂⟩, rfl⟩ := finSigmaFinEquiv.surjective c₂
      obtain ⟨⟨d₃, j₃⟩, rfl⟩ := finSigmaFinEquiv.surjective c₃
      obtain rfl : d₁ = σ b := by_contra fun h ↦ by simp [h] at h1
      obtain rfl : d₃ = σ b := by_contra fun h ↦ by simp [h] at h3
      obtain ⟨rfl, hj12, hj23⟩ := eq_of_finSigma_between h12 h23
      simpa using (hblocks b).1.row_eq_one_of_le_of_le i hj12 hj23
        (by simpa using h1) (by simpa using h3))
    (fun c r₁ r₂ r₃ h12 h23 h1 h3 ↦ by
      obtain ⟨⟨d, j⟩, rfl⟩ := finSigmaFinEquiv.surjective c
      obtain ⟨⟨b₁, i₁⟩, rfl⟩ := finSigmaFinEquiv.surjective r₁
      obtain ⟨⟨b₂, i₂⟩, rfl⟩ := finSigmaFinEquiv.surjective r₂
      obtain ⟨⟨b₃, i₃⟩, rfl⟩ := finSigmaFinEquiv.surjective r₃
      have hd1 : d = σ b₁ := by_contra fun h ↦ by simp [h] at h1
      have hd3 : d = σ b₃ := by_contra fun h ↦ by simp [h] at h3
      obtain rfl : b₃ = b₁ := σ.injective (hd3.symm.trans hd1)
      obtain ⟨rfl, hi12, hi23⟩ := eq_of_finSigma_between h12 h23; subst hd1
      simpa using (hblocks _).1.col_eq_one_of_le_of_le j hi12 hi23
        (by simpa using h1) (by simpa using h3)),
   ⟨fun r ↦ by
      obtain ⟨⟨b, i⟩, rfl⟩ := finSigmaFinEquiv.surjective r
      obtain ⟨j, hj⟩ := exists_one_in_row (hblocks b).1.isZeroOneValued (hblocks b).2.2.1 i
      exact (rowSum_eq_card_filter hzo _).symm ▸ Finset.card_pos.mpr
        ⟨finSigmaFinEquiv ⟨σ b, j⟩, mem_filter.mpr ⟨mem_univ _, by simpa [M] using hj⟩⟩,
    fun c ↦ by
      obtain ⟨⟨d, j⟩, rfl⟩ := finSigmaFinEquiv.surjective c
      obtain ⟨b, rfl⟩ := σ.surjective d
      obtain ⟨i, hi⟩ := exists_one_in_col (hblocks b).1.isZeroOneValued (hblocks b).2.2.1 j
      exact (colSum_eq_card_filter hzo _).symm ▸ Finset.card_pos.mpr
        ⟨finSigmaFinEquiv ⟨b, i⟩, mem_filter.mpr ⟨mem_univ _, by simpa [M] using hi⟩⟩⟩⟩

private def rowReach (A : Matrix (Fin m) (Fin n) ℕ) (i₁ i₂ : Fin m) : Prop := ∃ j₁ j₂ : Fin n,
  A i₁ j₁ = 1 ∧ A i₂ j₂ = 1 ∧ Relation.ReflTransGen (rookAdj A) (i₁, j₁) (i₂, j₂)
private lemma rowReach_refl {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsGenPolyomino A) (i : Fin m) :
    rowReach A i i :=
  let ⟨j, hj⟩ := exists_one_in_row hA.1.isZeroOneValued hA.2 i; ⟨j, j, hj, hj, .refl⟩
private lemma rowReach_symm {A : Matrix (Fin m) (Fin n) ℕ} {i₁ i₂ : Fin m}
    (h : rowReach A i₁ i₂) : rowReach A i₂ i₁ :=
  let ⟨j₁, j₂, h1, h2, hp⟩ := h; ⟨j₂, j₁, h2, h1, rookPath_symm hp⟩
private lemma rookReach_of_rowReach {A : Matrix (Fin m) (Fin n) ℕ} (hrc : IsRowConvex A)
    {i₁ i₂ : Fin m} (h : rowReach A i₁ i₂) {j₁ j₂ : Fin n} (h1 : A i₁ j₁ = 1) (h2 : A i₂ j₂ = 1) :
    Relation.ReflTransGen (rookAdj A) (i₁, j₁) (i₂, j₂) := let ⟨_, _, h1', h2', hp⟩ := h
  ((rookReach_of_same_row hrc h1 h1').trans hp).trans (rookReach_of_same_row hrc h2' h2)
private lemma rowReach_trans {A : Matrix (Fin m) (Fin n) ℕ} (hrc : IsRowConvex A)
    {i₁ i₂ i₃ : Fin m} (h12 : rowReach A i₁ i₂) (h23 : rowReach A i₂ i₃) : rowReach A i₁ i₃ :=
  let ⟨j₁, _, h1, h2, hp12⟩ := h12; let ⟨_, j₃, h2', h3, hp23⟩ := h23
  ⟨j₁, j₃, h1, h3, (hp12.trans (rookReach_of_same_row hrc h2 h2')).trans hp23⟩

private lemma rowReach_of_between {A : Matrix (Fin m) (Fin n) ℕ} {i₁ i i₂ : Fin m}
    (hreach : rowReach A i₁ i₂) (h1 : i₁ ≤ i) (h2 : i ≤ i₂) : rowReach A i₁ i := by
  obtain ⟨j₁, j₂, hj1, hj2, hpath⟩ := hreach
  rcases eq_or_lt_of_le h1 with rfl | h1lt; · exact ⟨j₁, j₁, hj1, hj1, .refl⟩
  rcases eq_or_lt_of_le h2 with rfl | h2lt; · exact ⟨j₁, j₂, hj1, hj2, hpath⟩
  obtain ⟨u, v, hpu, huv, hu, hnv⟩ := exists_exit_of_rookPath_prefix
    (fun p : Fin m × Fin n ↦ p.1 < i) hpath h1lt (not_lt.mpr h2)
  rcases huv.2.2 with ⟨hr, _⟩ | ⟨_, hr | hr⟩
  · exact absurd (hr ▸ hu) hnv
  · have hvi : v.1 = i := Fin.ext (le_antisymm (hr ▸ Nat.succ_le_of_lt hu) (not_lt.mp hnv))
    exact ⟨j₁, v.2, hj1, hvi ▸ huv.2.1, hvi ▸ hpu.tail huv⟩
  · exact absurd (lt_of_le_of_lt (Fin.le_def.mpr (by omega)) hu) hnv

private lemma colReach_of_between {A : Matrix (Fin m) (Fin n) ℕ} (hrc : IsRowConvex A)
    {r i₁ i₂ : Fin m} (hr1 : rowReach A r i₁) (hr2 : rowReach A r i₂)
    {j₁ j j₂ : Fin n} (hj1 : A i₁ j₁ = 1) (hj2 : A i₂ j₂ = 1) (h1 : j₁ ≤ j) (h2 : j ≤ j₂) :
    ∃ i : Fin m, rowReach A r i ∧ A i j = 1 := by
  rcases eq_or_lt_of_le h1 with rfl | h1lt; · exact ⟨i₁, hr1, hj1⟩
  rcases eq_or_lt_of_le h2 with rfl | h2lt; · exact ⟨i₂, hr2, hj2⟩
  obtain ⟨u, v, hpu, huv, hu, hnv⟩ := exists_exit_of_rookPath_prefix
    (fun p : Fin m × Fin n ↦ p.2 < j) (rookReach_of_rowReach hrc
      (rowReach_trans hrc (rowReach_symm hr1) hr2) hj1 hj2) h1lt (not_lt.mpr h2)
  rcases huv.2.2 with ⟨_, hc | hc⟩ | ⟨hc, _⟩
  · have hvj : v.2 = j := Fin.ext (le_antisymm (hc ▸ Nat.succ_le_of_lt hu) (not_lt.mp hnv))
    exact ⟨v.1, rowReach_trans hrc hr1 ⟨j₁, v.2, hj1, huv.2.1, hpu.tail huv⟩, hvj ▸ huv.2.1⟩
  · exact absurd (lt_of_le_of_lt (Fin.le_def.mpr (by omega)) hu) hnv
  · exact absurd (hc ▸ hu) hnv

private lemma finset_eq_Icc_of_convex {N : ℕ} {S : Finset (Fin N)} (hne : S.Nonempty)
    (hconv : ∀ x y z : Fin N, x ≤ y → y ≤ z → x ∈ S → z ∈ S → y ∈ S) :
    S = Finset.Icc (S.min' hne) (S.max' hne) :=
  Finset.ext fun _ ↦ ⟨fun hx ↦ mem_Icc.mpr ⟨S.min'_le _ hx, S.le_max' _ hx⟩,
    fun hx ↦ let ⟨hlo, hhi⟩ := mem_Icc.mp hx; hconv _ _ _ hlo hhi (S.min'_mem _) (S.max'_mem _)⟩

private lemma finset_partition_lt {k N : ℕ} (S : Fin k → Finset (Fin N))
    (hne : ∀ x, (S x).Nonempty)
    (hconv : ∀ x a b c, a ≤ b → b ≤ c → a ∈ S x → c ∈ S x → b ∈ S x)
    (hdisj : Pairwise fun x y ↦ Disjoint (S x) (S y))
    (hmono : ∀ x y : Fin k, x < y → (S x).min' (hne x) < (S y).min' (hne y))
    (hcover : ∀ z : Fin N, ∃ x, z ∈ S x) : (∑ x : Fin k, (S x).card) = N ∧
    (∀ (hsum : (∑ x : Fin k, (S x).card) = N) (x₀ : Fin k) (i : Fin (S x₀).card),
      (finCongr hsum (finSigmaFinEquiv ⟨x₀, i⟩) : ℕ) = ((S x₀).min' (hne x₀) : ℕ) + i.1 ∧
      finCongr hsum (finSigmaFinEquiv ⟨x₀, i⟩) ∈ S x₀) := by
  have hcross : ∀ {x y : Fin k}, x < y → ∀ a ∈ S x, ∀ b ∈ S y, a < b := fun hxy a ha b hb ↦
    not_le.mp fun hle ↦ disjoint_left.mp (hdisj hxy.ne) (hconv _ _ _ _ (hmono _ _ hxy).le
      ((S _).min'_le b hb |>.trans hle) ((S _).min'_mem (hne _)) ha) ((S _).min'_mem (hne _))
  have hsum : (∑ x : Fin k, (S x).card) = N := by
    rw [← Finset.card_biUnion fun _ _ _ _ h ↦ hdisj h, show Finset.univ.biUnion S = univ from
      Finset.ext fun z ↦ ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_biUnion.mpr (by simpa using hcover z)⟩,
      Finset.card_univ, Fintype.card_fin]
  have hpref : ∀ x₀, ∑ x ∈ Finset.Iio x₀, (S x).card = ((S x₀).min' (hne x₀) : ℕ) := fun x₀ ↦ by
    rw [← Finset.card_biUnion fun _ _ _ _ h ↦ hdisj h, ← Fin.card_Iio ((S x₀).min' (hne x₀))]
    congr 1; ext z; simp only [mem_biUnion, mem_Iio]
    refine ⟨fun ⟨x, hx, hz⟩ ↦ hcross hx z hz _ ((S x₀).min'_mem (hne x₀)), fun hz ↦ ?_⟩
    obtain ⟨x, hx⟩ := hcover z; refine ⟨x, lt_of_not_ge fun hle ↦ ?_, hx⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact absurd ((S x₀).min'_le z hx) (not_le.mpr hz)
    · exact absurd (hcross hlt _ ((S x₀).min'_mem (hne x₀)) z hx) (not_lt.mpr hz.le)
  refine ⟨hsum, fun hsum' x₀ i ↦ ?_⟩
  have hval : (finCongr hsum' (finSigmaFinEquiv ⟨x₀, i⟩) : ℕ) =
      ((S x₀).min' (hne x₀) : ℕ) + i.1 := by
    simp only [finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
    rw [sum_fin_lt_eq_sum_Iio (fun x ↦ (S x).card) x₀, hpref x₀]
  have hicc := finset_eq_Icc_of_convex (hne x₀) (hconv x₀)
  have hcard : (S x₀).card = ((S x₀).max' (hne x₀) : ℕ) + 1 - ((S x₀).min' (hne x₀) : ℕ) := by
    conv_lhs => rw [hicc, Fin.card_Icc]
  have := (S x₀).min'_le _ ((S x₀).max'_mem (hne x₀)); have := i.2
  refine ⟨hval, ?_⟩; rw [hicc, Finset.mem_Icc]
  exact ⟨Fin.le_def.mpr (by rw [hval]; omega), Fin.le_def.mpr (by rw [hval]; omega)⟩

private lemma rookAdj_block_of_shift {rSz cSz r₀ c₀ : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    {rowMap : Fin rSz → Fin m} {colMap : Fin cSz → Fin n}
    (hr : ∀ i, (rowMap i : ℕ) = r₀ + i.1) (hc : ∀ j, (colMap j : ℕ) = c₀ + j.1)
    {i₁ i₂ : Fin rSz} {j₁ j₂ : Fin cSz}
    (h : rookAdj A (rowMap i₁, colMap j₁) (rowMap i₂, colMap j₂)) :
    rookAdj (Matrix.of fun i j ↦ A (rowMap i) (colMap j)) (i₁, j₁) (i₂, j₂) := ⟨h.1, h.2.1, by
  rcases h.2.2 with ⟨hr', hc'⟩ | ⟨hc', hr'⟩
  · have := congrArg Fin.val hr'; rw [hr, hr] at this; rw [hc, hc] at hc'; dsimp at *
    exact .inl ⟨Fin.ext (by omega), hc'.imp (by omega) (by omega)⟩
  · have := congrArg Fin.val hc'; rw [hc, hc] at this; rw [hr, hr] at hr'; dsimp at *
    exact .inr ⟨Fin.ext (by omega), hr'.imp (by omega) (by omega)⟩⟩

/-- **Structure theorem (L345, converse):** Every generalized polyomino arises from a permutation
matrix by replacing its `1`s with polyomino blocks. -/
theorem exists_genPolyominoMatrix_of_isGenPolyomino {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsGenPolyomino A) :
    ∃ (k : ℕ) (σ : Equiv.Perm (Fin k)) (rowSize colSize : Fin k → ℕ)
      (hm : (∑ b, rowSize b) = m) (hn : (∑ c, colSize c) = n)
      (blocks : ∀ b : Fin k, Matrix (Fin (rowSize b)) (Fin (colSize (σ b))) ℕ),
      (∀ b : Fin k, IsPolyomino (blocks b)) ∧
      Matrix.reindex (finCongr hm) (finCongr hn)
        (genPolyominoMatrix σ rowSize colSize blocks) = A := by
  classical
  let classRows : Fin m → Finset (Fin m) := fun i ↦ univ.filter (rowReach A i)
  let classCols : Fin m → Finset (Fin n) :=
    fun i ↦ univ.filter fun j ↦ ∃ i', rowReach A i i' ∧ A i' j = 1
  have hR_mem {i i'} : i' ∈ classRows i ↔ rowReach A i i' := by simp [classRows]
  have hC_mem {i j} : j ∈ classCols i ↔ ∃ i', rowReach A i i' ∧ A i' j = 1 := by simp [classCols]
  have hR_ne i : (classRows i).Nonempty := ⟨i, hR_mem.mpr (rowReach_refl hA i)⟩
  have hC_ne i : (classCols i).Nonempty :=
    let ⟨j, hj⟩ := exists_one_in_row hA.1.isZeroOneValued hA.2 i
    ⟨j, hC_mem.mpr ⟨i, rowReach_refl hA i, hj⟩⟩
  have hR_conv : ∀ i a b c, a ≤ b → b ≤ c → a ∈ classRows i → c ∈ classRows i → b ∈ classRows i :=
    fun _ _ _ _ hab hbc ha hc ↦ hR_mem.mpr (rowReach_trans hA.1.1 (hR_mem.mp ha)
      (rowReach_of_between (rowReach_trans hA.1.1 (rowReach_symm (hR_mem.mp ha))
        (hR_mem.mp hc)) hab hbc))
  have hC_conv : ∀ i a b c, a ≤ b → b ≤ c → a ∈ classCols i → c ∈ classCols i → b ∈ classCols i :=
    fun _ _ _ _ hab hbc ha hc ↦ let ⟨_, hr1, hj1⟩ := hC_mem.mp ha
      let ⟨_, hr2, hj2⟩ := hC_mem.mp hc
      hC_mem.mpr (colReach_of_between hA.1.1 hr1 hr2 hj1 hj2 hab hbc)
  have hR_disj {i₁ i₂} (hne : ¬ rowReach A i₁ i₂) : Disjoint (classRows i₁) (classRows i₂) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦
      hne (rowReach_trans hA.1.1 (hR_mem.mp hx1) (rowReach_symm (hR_mem.mp hx2)))
  have hC_disj {i₁ i₂} (hne : ¬ rowReach A i₁ i₂) : Disjoint (classCols i₁) (classCols i₂) :=
    disjoint_left.mpr fun _ hj1 hj2 ↦ let ⟨_, hra, hja⟩ := hC_mem.mp hj1
      let ⟨_, hrb, hjb⟩ := hC_mem.mp hj2; hne (rowReach_trans hA.1.1 hra (rowReach_trans hA.1.1
        ⟨_, _, hja, hjb, rookReach_of_same_col hA.1.2 hja hjb⟩ (rowReach_symm hrb)))
  let rowReps : Finset (Fin m) := univ.filter fun i ↦ ∀ i', rowReach A i i' → i ≤ i'
  have hrep_mem {i} : i ∈ rowReps ↔ ∀ i', rowReach A i i' → i ≤ i' := by simp [rowReps]
  have hrep_eq {r₁ r₂} h1 h2 (hr : rowReach A r₁ r₂) : r₁ = r₂ :=
    le_antisymm (hrep_mem.mp h1 _ hr) (hrep_mem.mp h2 _ (rowReach_symm hr))
  have hmin_rep i : (classRows i).min' (hR_ne i) ∈ rowReps := hrep_mem.mpr fun _ hr ↦
    (classRows i).min'_le _ (hR_mem.mpr
      (rowReach_trans hA.1.1 (hR_mem.mp ((classRows i).min'_mem (hR_ne i))) hr))
  have hmin_self {r} (hr : r ∈ rowReps) : (classRows r).min' (hR_ne r) = r :=
    le_antisymm ((classRows _).min'_le _ (hR_mem.mpr (rowReach_refl hA _)))
      (hrep_mem.mp hr _ (hR_mem.mp ((classRows _).min'_mem (hR_ne _))))
  let colMin : Fin m → Fin n := fun i ↦ (classCols i).min' (hC_ne i)
  have hcolMin_inj : Set.InjOn colMin (rowReps : Set (Fin m)) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    by_contra hne; exact disjoint_left.mp (hC_disj fun hr ↦ hne (hrep_eq hr₁ hr₂ hr))
      ((classCols r₁).min'_mem (hC_ne r₁)) (show colMin r₁ ∈ classCols r₂ by
        dsimp [colMin] at heq ⊢; rw [heq]; exact (classCols r₂).min'_mem (hC_ne r₂))
  let k := rowReps.card; let rowIso : Fin k ≃o rowReps := rowReps.orderIsoOfFin rfl
  let colIso : Fin k ≃o rowReps.image colMin :=
    (rowReps.image colMin).orderIsoOfFin (card_image_of_injOn hcolMin_inj)
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective
    (fun b ↦ colIso.symm ⟨colMin (rowIso b).1, mem_image_of_mem colMin (rowIso b).2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun b₁ b₂ heq ↦ by
      have h1 := congrArg (fun x ↦ (colIso x : Fin n)) heq
      simp only [OrderIso.apply_symm_apply] at h1
      exact rowIso.injective (Subtype.ext (hcolMin_inj (rowIso b₁).2 (rowIso b₂).2 h1)), rfl⟩)
  have hcolIso_σ b : (colIso (σ b) : Fin n) = colMin (rowIso b).1 :=
    congrArg Subtype.val (colIso.apply_symm_apply _)
  let R : Fin k → Finset (Fin m) := fun b ↦ classRows (rowIso b).1
  let C : Fin k → Finset (Fin n) := fun c ↦ classCols (rowIso (σ.symm c)).1
  have hC_mem' {b j} : j ∈ C (σ b) ↔ ∃ i', rowReach A (rowIso b).1 i' ∧ A i' j = 1 := by
    dsimp [C]; rw [σ.symm_apply_apply, hC_mem]
  have hRb_disj : Pairwise fun b₁ b₂ ↦ Disjoint (R b₁) (R b₂) := fun _ _ hne ↦ hR_disj fun hr ↦
    hne (rowIso.injective (Subtype.ext (hrep_eq (rowIso _).2 (rowIso _).2 hr)))
  have hCc_disj : Pairwise fun c₁ c₂ ↦ Disjoint (C c₁) (C c₂) := fun _ _ hne ↦ hC_disj fun hr ↦
    hne (σ.symm.injective (rowIso.injective (Subtype.ext (hrep_eq (rowIso _).2 (rowIso _).2 hr))))
  have hR_part := finset_partition_lt R (fun b ↦ hR_ne _) (fun b ↦ hR_conv _) hRb_disj
    (fun b₁ b₂ hlt ↦ by
      rw [hmin_self (rowIso b₁).2, hmin_self (rowIso b₂).2]; exact rowIso.lt_iff_lt.mpr hlt)
    fun i ↦ ⟨rowIso.symm ⟨_, hmin_rep i⟩, by
      dsimp [R]; rw [OrderIso.apply_symm_apply, hR_mem]
      exact rowReach_symm (hR_mem.mp ((classRows i).min'_mem (hR_ne i)))⟩
  have hC_part := finset_partition_lt C (fun c ↦ hC_ne _) (fun c ↦ hC_conv _) hCc_disj
    (fun c₁ c₂ hlt ↦ by
      have hminC c : (C c).min' (hC_ne _) = (colIso c : Fin n) := by
        have h := hcolIso_σ (σ.symm c); rw [σ.apply_symm_apply] at h; exact h.symm
      rw [hminC, hminC]; exact colIso.lt_iff_lt.mpr hlt)
    (fun j ↦ let ⟨i, hij⟩ := exists_one_in_col hA.1.isZeroOneValued hA.2 j
      ⟨σ (rowIso.symm ⟨_, hmin_rep i⟩), hC_mem'.mpr ⟨i, (by
        rw [OrderIso.apply_symm_apply]
        exact rowReach_symm (hR_mem.mp ((classRows i).min'_mem (hR_ne i)))), hij⟩⟩)
  let rowSize : Fin k → ℕ := fun b ↦ (R b).card; let colSize : Fin k → ℕ := fun c ↦ (C c).card
  have hm : (∑ b, rowSize b) = m := hR_part.1; have hn : (∑ c, colSize c) = n := hC_part.1
  let rowEquiv := finSigmaFinEquiv.trans (finCongr hm)
  let colEquiv := finSigmaFinEquiv.trans (finCongr hn)
  let blocks : ∀ b : Fin k, Matrix (Fin (rowSize b)) (Fin (colSize (σ b))) ℕ :=
    fun b i j ↦ A (rowEquiv ⟨b, i⟩) (colEquiv ⟨σ b, j⟩)
  refine ⟨k, σ, rowSize, colSize, hm, hn, blocks, fun b ↦ ?_, ?_⟩
  · have hb_zo : (blocks b).IsZeroOneValued := fun _ _ ↦ hA.1.isZeroOneValued _ _
    have hrv i : (rowEquiv ⟨b, i⟩ : ℕ) = ((R b).min' (hR_ne _) : ℕ) + i.1 := (hR_part.2 hm b i).1
    have hcv j : (colEquiv ⟨σ b, j⟩ : ℕ) = ((C (σ b)).min' (hC_ne _) : ℕ) + j.1 :=
      (hC_part.2 hn (σ b) j).1
    have hb_no : HasNoZeroLines (blocks b) := ⟨fun i ↦ by
      obtain ⟨c, hc⟩ := exists_one_in_row hA.1.isZeroOneValued hA.2 (rowEquiv ⟨b, i⟩)
      obtain ⟨⟨c', j⟩, hj⟩ := colEquiv.surjective c
      obtain rfl : c' = σ b := by_contra fun h ↦ disjoint_left.mp (hCc_disj h)
        (hj ▸ (hC_part.2 hn c' j).2) (hC_mem'.mpr ⟨_, hR_mem.mp (hR_part.2 hm b i).2, hc⟩)
      exact (rowSum_eq_card_filter hb_zo _).symm ▸ Finset.card_pos.mpr
        ⟨j, mem_filter.mpr ⟨mem_univ _, by dsimp [blocks]; rwa [hj]⟩⟩, fun j ↦ by
      obtain ⟨r, hr, _⟩ := hC_mem'.mp (hC_part.2 hn (σ b) j).2
      obtain ⟨⟨b', i⟩, hi⟩ := rowEquiv.surjective r
      obtain rfl : b' = b := by_contra fun h ↦ disjoint_left.mp (hRb_disj h)
        (hi ▸ (hR_part.2 hm b' i).2) (hR_mem.mpr hr)
      exact (colSum_eq_card_filter hb_zo _).symm ▸ Finset.card_pos.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, by dsimp [blocks]; rwa [hi]⟩⟩⟩
    refine ⟨isConvex_mk hb_zo
      (fun i j₁ j₂ j₃ _ _ ↦ hA.1.row_eq_one_of_le_of_le _
        (Fin.le_def.mpr (by rw [hcv j₁, hcv j₂]; omega))
        (Fin.le_def.mpr (by rw [hcv j₂, hcv j₃]; omega)))
      (fun j i₁ i₂ i₃ _ _ ↦ hA.1.col_eq_one_of_le_of_le _
        (Fin.le_def.mpr (by rw [hrv i₁, hrv i₂]; omega))
        (Fin.le_def.mpr (by rw [hrv i₂, hrv i₃]; omega))),
      hb_zo, hb_no, fun p₁ p₂ hp₁ hp₂ ↦ ?_⟩
    have hpath := rookReach_of_rowReach hA.1.1 (rowReach_trans hA.1.1
      (rowReach_symm (hR_mem.mp (hR_part.2 hm b p₁.1).2))
      (hR_mem.mp (hR_part.2 hm b p₂.1).2)) hp₁ hp₂
    suffices ∀ {q : Fin m × Fin n},
        Relation.ReflTransGen (rookAdj A) (rowEquiv ⟨b, p₁.1⟩, colEquiv ⟨σ b, p₁.2⟩) q →
        ∃ i j, rowEquiv ⟨b, i⟩ = q.1 ∧ colEquiv ⟨σ b, j⟩ = q.2 ∧
          Relation.ReflTransGen (rookAdj (blocks b)) p₁ (i, j) by
      obtain ⟨i, j, hi, hj, hres⟩ := this hpath
      exact (Prod.ext (eq_of_heq (Sigma.ext_iff.mp (rowEquiv.injective hi)).2)
        (eq_of_heq (Sigma.ext_iff.mp (colEquiv.injective hj)).2) : (i, j) = p₂) ▸ hres
    intro q hq; induction hq with
    | refl => exact ⟨p₁.1, p₁.2, rfl, rfl, .refl⟩
    | @tail u v _ huv ih =>
      obtain ⟨iu, ju, hu1, hu2, hpu⟩ := ih
      have hrv' : v.1 ∈ R b := hR_mem.mpr (rowReach_trans hA.1.1
        (hu1 ▸ hR_mem.mp (hR_part.2 hm b iu).2) ⟨_, _, huv.1, huv.2.1, .tail .refl huv⟩)
      obtain ⟨⟨b', iv⟩, hv1⟩ := rowEquiv.surjective v.1
      obtain ⟨⟨c', jv⟩, hv2⟩ := colEquiv.surjective v.2
      obtain rfl : b = b' := by_contra fun h ↦
        disjoint_left.mp (hRb_disj h) hrv' (hv1 ▸ (hR_part.2 hm b' iv).2)
      obtain rfl : σ b = c' := by_contra fun h ↦
        disjoint_left.mp (hCc_disj h) (hC_mem'.mpr ⟨v.1, hR_mem.mp hrv', huv.2.1⟩)
          (hv2 ▸ (hC_part.2 hn c' jv).2)
      exact ⟨iv, jv, hv1, hv2,
        hpu.tail (rookAdj_block_of_shift hrv hcv (by rw [hu1, hu2, hv1, hv2]; exact huv))⟩
  · ext r c
    obtain ⟨⟨b, i⟩, rfl⟩ := rowEquiv.surjective r; obtain ⟨⟨d, j⟩, rfl⟩ := colEquiv.surjective c
    change genPolyominoMatrix σ rowSize colSize blocks
      (finSigmaFinEquiv ⟨b, i⟩) (finSigmaFinEquiv ⟨d, j⟩) = A (rowEquiv ⟨b, i⟩) (colEquiv ⟨d, j⟩)
    by_cases hdb : d = σ b
    · subst hdb; exact genPolyominoMatrix_apply_same σ rowSize colSize blocks b i j
    · rw [genPolyominoMatrix_apply_ne _ _ _ _ hdb]
      exact (eq_zero_of_ne_one hA.1.isZeroOneValued fun h1' ↦ disjoint_left.mp (hCc_disj hdb)
        (hC_part.2 hn d j).2 (hC_mem'.mpr ⟨_, hR_mem.mp (hR_part.2 hm b i).2, h1'⟩)).symm

/-! ### 4. Examples `\ref{ex:genpoly1}` and `\ref{ex:genpoly2}` -/

/-- Permutation `P` of Example `\ref{ex:genpoly1}`. -/
@[expose] def exGenPolyP : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
lemma exGenPolyP_permMatrix :
    exGenPolyP.permMatrix ℕ = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exGenPolyP]

/-- Polyomino `A₁` (`3 × 3`) of Example `\ref{ex:genpoly1}`. -/
@[expose] def exGenPolyA1 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![0, 1, 1], ![1, 1, 0], ![1, 0, 0]]
/-- Polyomino `A₂` (`3 × 3`) of Example `\ref{ex:genpoly1}`. -/
@[expose] def exGenPolyA2 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![0, 1, 1], ![1, 1, 1], ![1, 0, 0]]
/-- Polyomino `A₃` (`2 × 3`) of Example `\ref{ex:genpoly1}`. -/
@[expose] def exGenPolyA3 : Matrix (Fin 2) (Fin 3) ℕ := Matrix.of ![![1, 1, 1], ![0, 1, 1]]

/-- Displayed `8 × 9` generalized polyomino of Example `\ref{ex:genpoly1}` (L353–362). -/
@[expose] def exGenPolyM : Matrix (Fin 8) (Fin 9) ℕ := Matrix.of
  ![![0, 0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0, 0, 0]]

/-- Block family `(A₁, A₂, flipRows A₃)` producing `exGenPolyM`. -/
@[expose] def exGenPolyBlocks (b : Fin 3) :
    Matrix (Fin (![3, 3, 2] b)) (Fin (![3, 3, 3] (exGenPolyP b))) ℕ :=
  if h0 : b = 0 then h0 ▸ exGenPolyA1 else if h1 : b = 1 then h1 ▸ exGenPolyA2
  else (show b = 2 by fin_cases b <;> first | contradiction | rfl) ▸ flipRows exGenPolyA3

/-- Block family `(A₁, A₂, A₃)` using the literal L351 definition of `A₃`. -/
@[expose] def exGenPolyBlocksRaw (b : Fin 3) :
    Matrix (Fin (![3, 3, 2] b)) (Fin (![3, 3, 3] (exGenPolyP b))) ℕ :=
  if h0 : b = 0 then h0 ▸ exGenPolyA1 else if h1 : b = 1 then h1 ▸ exGenPolyA2
  else (show b = 2 by fin_cases b <;> first | contradiction | rfl) ▸ exGenPolyA3

/-- `exGenPolyA1`, `exGenPolyA2`, and `exGenPolyA3` are all polyominoes. -/
theorem exGenPolyA_isPolyomino :
    IsPolyomino exGenPolyA1 ∧ IsPolyomino exGenPolyA2 ∧ IsPolyomino exGenPolyA3 :=
  ⟨isPolyomino_of_two_spine_cols (by decide) (by decide) (i₁ := 1) (j₀ := 1) (j₁ := 0) (by decide)
    (by decide) (by decide), isPolyomino_of_two_spine_cols (by decide) (by decide) (i₁ := 1)
    (j₀ := 1) (j₁ := 0) (by decide) (by decide) (by decide), isPolyomino_of_two_spine_cols
    (by decide) (by decide) (i₁ := 0) (j₀ := 1) (j₁ := 1) (by decide) (by decide) (by decide)⟩

/-- Each block in `exGenPolyBlocks` is a polyomino (`\ref{ex:genpoly1}`). -/
theorem exGenPolyBlocks_isPolyomino (b : Fin 3) : IsPolyomino (exGenPolyBlocks b) := by
  rcases b with ⟨_ | _ | _ | b, hb⟩
  · exact exGenPolyA_isPolyomino.1
  · exact exGenPolyA_isPolyomino.2.1
  · exact (isPolyomino_flipRows_iff exGenPolyA3).mpr exGenPolyA_isPolyomino.2.2
  · omega

/-- `exGenPolyM` is a generalized polyomino. -/
theorem exGenPolyM_isGenPolyomino : IsGenPolyomino exGenPolyM :=
  ⟨isConvex_of_intervalBounds ![4, 3, 3, 7, 6, 6, 1, 0] ![5, 4, 3, 8, 8, 6, 2, 2]
      ![7, 6, 6, 1, 0, 0, 4, 3, 3] ![7, 7, 7, 2, 1, 0, 5, 4, 4]
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide) (by decide), by decide⟩

/-- `exGenPolyM` matches `(A₁, A₂, flipRows A₃)` while literal `exGenPolyBlocksRaw` differs at
`(6, 0)`. -/
theorem exGenPolyM_eq_genPolyominoMatrix :
    Matrix.reindex (finCongr (by decide : (∑ b : Fin 3, ![3, 3, 2] b) = 8))
      (finCongr (by decide : (∑ c : Fin 3, ![3, 3, 3] c) = 9))
      (genPolyominoMatrix exGenPolyP ![3, 3, 2] ![3, 3, 3] exGenPolyBlocks) = exGenPolyM ∧
    Matrix.reindex (finCongr (by decide : (∑ b : Fin 3, ![3, 3, 2] b) = 8))
      (finCongr (by decide : (∑ c : Fin 3, ![3, 3, 3] c) = 9))
      (genPolyominoMatrix exGenPolyP ![3, 3, 2] ![3, 3, 3] exGenPolyBlocksRaw)
        ⟨6, by decide⟩ ⟨0, by decide⟩ = 1 ∧ exGenPolyM ⟨6, by decide⟩ ⟨0, by decide⟩ = 0 :=
  ⟨by decide, by decide, by decide⟩

/-- Example `\ref{ex:genpoly2}`: the diagram of `exGenPolyM` matches Lemma `\ref{lem:diagram}`. -/
theorem exGenPolyM_diagram_eq : ∀ b c : Fin 3, ∀ i : Fin (![3, 3, 2] b), ∀ j : Fin (![3, 3, 3] c),
    inDiagram exGenPolyM
      (finCongr (by decide : (∑ b : Fin 3, ![3, 3, 2] b) = 8) (finSigmaFinEquiv ⟨b, i⟩),
       finCongr (by decide : (∑ c : Fin 3, ![3, 3, 3] c) = 9) (finSigmaFinEquiv ⟨c, j⟩)) ↔
    (if h : c = exGenPolyP b then inDiagram (exGenPolyBlocks b) (i, h ▸ j)
      else inDiagram (exGenPolyP.permMatrix ℕ) (b, c)) := fun b c i j ↦ by
  rw [← exGenPolyM_eq_genPolyominoMatrix.1]
  have hre : ∀ {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
      (A : Matrix (Fin m₁) (Fin n₁) ℕ) r s, inDiagram (Matrix.reindex (finCongr hm)
        (finCongr hn) A) (finCongr hm r, finCongr hn s) ↔ inDiagram A (r, s) := by
    intro _ _ _ _ hm hn _ _ _; subst hm; subst hn; simp
  rw [hre]; exact inDiagram_genPolyominoMatrix_iff exGenPolyP ![3, 3, 2] ![3, 3, 3]
    exGenPolyBlocks (by decide) (by decide) b c i j

/-- Ranked essential set of `exGenPolyM` (`\ref{ex:genpoly2}`). -/
theorem exGenPolyM_rankedEssentialSet : rankedEssentialSet exGenPolyM =
    {(⟨0, by decide⟩, ⟨3, by decide⟩, 0), (⟨3, by decide⟩, ⟨6, by decide⟩, 5),
     (⟨5, by decide⟩, ⟨2, by decide⟩, 0), (⟨6, by decide⟩, ⟨0, by decide⟩, 0)} := by decide

end Papers.arxiv_2101_04148
