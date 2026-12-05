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
public import Mathlib.Order.Cover
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Defs.Lattice

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases

/-!
# The Poset and Lattice of Convex `(0,1)`-Matrices

Formalization under standard Lean axioms of the poset and lattice structure on convex
`(0,1)`-matrices $\mathcal{C}_{m,n}$ from Section 5 of Richard A. Brualdi and Geir Dahl,
*Convex $(0,1)$-Matrices and Their Epitopes* (`arXiv:2101.04148v1`, lines 1042–1085, 1122–1133).

## Main declarations

* `ConvexMatrix`: the finite bounded poset $(\mathcal{C}_{m,n}, \le)$ with `⊥ = 0` and
  `⊤ = allOnes m n`.
* `interMatrix`, `IsConvex.interMatrix`: entrywise meet and meet closure (`\ref{lem:wedge}`).
* `convexHull`, `ConvexMatrix.sup_val`, `IsConvex.sup_eq_convexHull`: convex hull
  $\overline{A}^c$ and lattice structure (`\ref{th:lattice}`).
* `convexStep`, `iterate_convexStep_eq_convexHull`: iterative closure in `≤ m * n` steps.
* `exClosureA`, `exClosureRes`, `convexHull_exClosureA`: Example `\ref{ex:closure}`.
* `exNonDistribC1`–`exNonDistribC3`, `not_distrib_1x3`, `not_distrib_of_ge`,
  `not_distribLattice_of_ge`: non-distributivity for all `m ≥ 1`, `n ≥ 3`.
* `onesCount`, `setEntry`, `covBy_of_onesCount_eq_succ`, `exists_covBy_downward`,
  `exists_covBy_chain_to_bot`, `exists_covBy_chain_from_bot`: `+1`-cover sufficiency, downward
  single-`1` removal, and `CovBy`-chains to `⊥`.

## Source correspondence & formalization notes

Corresponds to Section 5 (`\ref{sec:poset}`, `\ref{lem:wedge}`, `\ref{th:lattice}`,
`\ref{ex:closure}`, lines 1122–1133) of `arXiv:2101.04148v1`. Formalization notes: None.
-/

public section

namespace Papers.arxiv_2101_04148

open Finset
open scoped Matrix

variable {m n : ℕ}

/-! ### 1. The poset of convex `(0,1)`-matrices -/

/-- The type `ConvexMatrix m n` ($\mathcal{C}_{m,n}$) of `m × n` convex `(0,1)`-matrices. -/
@[ext]
structure ConvexMatrix (m n : ℕ) where
  /-- The underlying `m × n` `ℕ`-valued matrix. -/
  val : Matrix (Fin m) (Fin n) ℕ
  /-- Proof that `val` is convex. -/
  isConvex : IsConvex val
  deriving DecidableEq

@[simp] lemma ConvexMatrix.val_mk (M : Matrix (Fin m) (Fin n) ℕ) (hM : IsConvex M) :
    (⟨M, hM⟩ : ConvexMatrix m n).val = M := rfl

@[simp] lemma ConvexMatrix.eta (C : ConvexMatrix m n) :
    (⟨C.val, C.isConvex⟩ : ConvexMatrix m n) = C := rfl

instance instFintypeConvexMatrix : Fintype (ConvexMatrix m n) :=
  Fintype.ofEquiv
    { B : Fin m → Fin n → Bool // IsConvex (Matrix.of fun i j ↦ if B i j then 1 else 0) }
    { toFun := fun B ↦ ⟨Matrix.of fun i j ↦ if B.1 i j then 1 else 0, B.2⟩
      invFun := fun C ↦ ⟨fun i j ↦ decide (C.val i j = 1), by
        have heq : (Matrix.of fun i j ↦ if decide (C.val i j = 1) then 1 else 0) = C.val := by
          ext i j; rcases C.isConvex.isZeroOneValued i j with h | h <;> simp [h]
        simpa only [heq] using C.isConvex⟩
      left_inv := fun B ↦ by
        ext i j; simp only [Matrix.of_apply]; by_cases hb : B.1 i j = true <;> simp [hb]
      right_inv := fun C ↦ by
        ext i j; simp only [Matrix.of_apply]
        rcases C.isConvex.isZeroOneValued i j with h | h <;> simp [h] }

instance instPartialOrderConvexMatrix : PartialOrder (ConvexMatrix m n) where
  le A B := ∀ i : Fin m, ∀ j : Fin n, A.val i j ≤ B.val i j
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h1 h2 i j := (h1 i j).trans (h2 i j)
  le_antisymm _ _ h1 h2 := by ext i j; exact le_antisymm (h1 i j) (h2 i j)

instance instDecidableRelLEConvexMatrix : DecidableRel (α := ConvexMatrix m n) (· ≤ ·) :=
  fun _ _ ↦ @Fintype.decidableForallFintype (Fin m) _
    (fun _ ↦ @Fintype.decidableForallFintype (Fin n) _ (fun _ ↦ inferInstance) _) _

instance instDecidableRelLTConvexMatrix : DecidableRel (α := ConvexMatrix m n) (· < ·) :=
  fun A B ↦ decidable_of_iff (A ≤ B ∧ ¬ B ≤ A) lt_iff_le_not_ge.symm

@[simp, grind =] lemma ConvexMatrix.le_iff (A B : ConvexMatrix m n) :
    A ≤ B ↔ ∀ i : Fin m, ∀ j : Fin n, A.val i j ≤ B.val i j := Iff.rfl

lemma ConvexMatrix.lt_iff (A B : ConvexMatrix m n) :
    A < B ↔ (∀ i j, A.val i j ≤ B.val i j) ∧ ∃ i j, A.val i j < B.val i j := by
  rw [lt_iff_le_not_ge, ConvexMatrix.le_iff, ConvexMatrix.le_iff]; push Not; rfl

lemma ConvexMatrix.eq_one_of_le {A B : ConvexMatrix m n} (h : A ≤ B) {i : Fin m} {j : Fin n}
    (hA : A.val i j = 1) : B.val i j = 1 := by
  have h1 : 1 ≤ B.val i j := hA ▸ (ConvexMatrix.le_iff A B).mp h i j
  have h2 : B.val i j ≤ 1 := entry_le_one B.isConvex.isZeroOneValued i j
  omega

lemma ConvexMatrix.le_iff_imp (A B : ConvexMatrix m n) :
    A ≤ B ↔ ∀ i j, A.val i j = 1 → B.val i j = 1 := by
  refine ⟨fun h i j hA ↦ ConvexMatrix.eq_one_of_le h hA, fun h i j ↦ ?_⟩
  rcases A.isConvex.isZeroOneValued i j with h0 | h1
  · simp [h0]
  · simp [h1, h i j h1]

lemma ConvexMatrix.lt_iff_exists (A B : ConvexMatrix m n) :
    A < B ↔ A ≤ B ∧ ∃ i j, A.val i j = 0 ∧ B.val i j = 1 := by
  rw [ConvexMatrix.lt_iff, ← ConvexMatrix.le_iff]
  refine and_congr Iff.rfl ⟨fun ⟨i, j, hij⟩ ↦ ⟨i, j, ?_⟩, fun ⟨i, j, h0, h1⟩ ↦ ⟨i, j, ?_⟩⟩
  · have := entry_le_one B.isConvex.isZeroOneValued i j; omega
  · omega

instance instBotConvexMatrix : Bot (ConvexMatrix m n) where bot := ⟨0, isConvex_zero⟩
instance instTopConvexMatrix : Top (ConvexMatrix m n) where top := ⟨allOnes m n, isConvex_allOnes⟩

@[simp, grind =] lemma ConvexMatrix.bot_val : (⊥ : ConvexMatrix m n).val = 0 := rfl
@[simp, grind =] lemma ConvexMatrix.top_val : (⊤ : ConvexMatrix m n).val = allOnes m n := rfl

instance instBoundedOrderConvexMatrix : BoundedOrder (ConvexMatrix m n) where
  bot_le C i j := by simp
  le_top C i j := by simpa using entry_le_one C.isConvex.isZeroOneValued i j

/-! ### 2. Intersection and meet semilattice (`lem:wedge`) -/

/-- Entrywise minimum (intersection) `C₁ ∧ C₂` of two `ℕ`-valued matrices. -/
@[expose] def interMatrix (A B : Matrix (Fin m) (Fin n) ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦ min (A i j) (B i j)

lemma interMatrix_def (A B : Matrix (Fin m) (Fin n) ℕ) :
    interMatrix A B = Matrix.of fun i j ↦ min (A i j) (B i j) := rfl

@[simp, grind =] lemma interMatrix_apply (A B : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) (j : Fin n) :
    interMatrix A B i j = min (A i j) (B i j) := rfl

lemma isZeroOneValued_interMatrix {A B : Matrix (Fin m) (Fin n) ℕ}
    (hA : A.IsZeroOneValued) (hB : B.IsZeroOneValued) : (interMatrix A B).IsZeroOneValued := by
  intro i j; rcases hA i j with ha | ha <;> rcases hB i j with hb | hb <;> simp [ha, hb]

lemma interMatrix_eq_one_iff {A B : Matrix (Fin m) (Fin n) ℕ}
    (hA : A.IsZeroOneValued) (hB : B.IsZeroOneValued) {i : Fin m} {j : Fin n} :
    interMatrix A B i j = 1 ↔ A i j = 1 ∧ B i j = 1 := by
  rcases hA i j with ha | ha <;> rcases hB i j with hb | hb <;> simp [ha, hb]

/-- Lemma `\ref{lem:wedge}`: the intersection `interMatrix A B` of two convex matrices is convex. -/
theorem isConvex_interMatrix {A B : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A) (hB : IsConvex B) :
    IsConvex (interMatrix A B) := by
  have hzo := isZeroOneValued_interMatrix hA.isZeroOneValued hB.isZeroOneValued
  refine isConvex_mk hzo (fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_) (fun j i₁ i₂ i₃ h12 h23 h1 h3 ↦ ?_)
  · rw [interMatrix_eq_one_iff hA.isZeroOneValued hB.isZeroOneValued] at h1 h3 ⊢
    exact ⟨hA.row_eq_one_of_le_of_le i h12 h23 h1.1 h3.1,
      hB.row_eq_one_of_le_of_le i h12 h23 h1.2 h3.2⟩
  · rw [interMatrix_eq_one_iff hA.isZeroOneValued hB.isZeroOneValued] at h1 h3 ⊢
    exact ⟨hA.col_eq_one_of_le_of_le j h12 h23 h1.1 h3.1,
      hB.col_eq_one_of_le_of_le j h12 h23 h1.2 h3.2⟩

alias IsConvex.interMatrix := isConvex_interMatrix

instance instSemilatticeInfConvexMatrix : SemilatticeInf (ConvexMatrix m n) :=
  { instPartialOrderConvexMatrix with
    inf := fun A B ↦ ⟨interMatrix A.val B.val, A.isConvex.interMatrix B.isConvex⟩
    inf_le_left := fun _ _ _ _ ↦ min_le_left _ _
    inf_le_right := fun _ _ _ _ ↦ min_le_right _ _
    le_inf := fun _ _ _ hAB hAC i j ↦ le_min (hAB i j) (hAC i j) }

@[simp, grind =] lemma ConvexMatrix.inf_val (A B : ConvexMatrix m n) :
    (A ⊓ B).val = interMatrix A.val B.val := rfl

/-! ### 3. Convex hull and lattice structure (`th:lattice`) -/

/-- The convex hull $\overline{A}^c$ of a `(0,1)`-valued matrix `A`, defined as the meet of all
convex matrices `C : ConvexMatrix m n` satisfying `A ≤ C.val` (defaulting to `allOnes m n` when
no convex upper bound exists). -/
@[expose] def convexHull (A : Matrix (Fin m) (Fin n) ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  let _ : DecidablePred (fun C : ConvexMatrix m n ↦ ∀ i j, A i j ≤ C.val i j) := fun _ ↦
    @Fintype.decidableForallFintype (Fin m) _
      (fun _ ↦ @Fintype.decidableForallFintype (Fin n) _ (fun _ ↦ inferInstance) _) _
  let S : Finset (ConvexMatrix m n) := univ.filter fun C ↦ ∀ i j, A i j ≤ C.val i j
  if hS : S.Nonempty then (S.inf' hS id).val else (⊤ : ConvexMatrix m n).val

lemma convexHull_def (A : Matrix (Fin m) (Fin n) ℕ) :
    convexHull A =
      let _ : DecidablePred (fun C : ConvexMatrix m n ↦ ∀ i j, A i j ≤ C.val i j) := fun _ ↦
        @Fintype.decidableForallFintype (Fin m) _
          (fun _ ↦ @Fintype.decidableForallFintype (Fin n) _ (fun _ ↦ inferInstance) _) _
      let S : Finset (ConvexMatrix m n) := univ.filter fun C ↦ ∀ i j, A i j ≤ C.val i j
      if hS : S.Nonempty then (S.inf' hS id).val else (⊤ : ConvexMatrix m n).val := rfl

/-- The convex hull of any matrix is convex. -/
theorem isConvex_convexHull (A : Matrix (Fin m) (Fin n) ℕ) : IsConvex (convexHull A) := by
  rw [convexHull_def]; dsimp only
  split_ifs with hS
  · exact (Finset.inf' _ hS id).isConvex
  · exact (⊤ : ConvexMatrix m n).isConvex

/-- Every `{0,1}`-valued matrix is entrywise at most its convex hull. -/
theorem le_convexHull {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued) (i : Fin m)
    (j : Fin n) : A i j ≤ convexHull A i j := by
  rw [convexHull_def]; dsimp only
  let _ : DecidablePred (fun C : ConvexMatrix m n ↦ ∀ i' j', A i' j' ≤ C.val i' j') := fun _ ↦
    @Fintype.decidableForallFintype (Fin m) _
      (fun _ ↦ @Fintype.decidableForallFintype (Fin n) _ (fun _ ↦ inferInstance) _) _
  have htop : (⊤ : ConvexMatrix m n) ∈ univ.filter fun C : ConvexMatrix m n ↦
      ∀ i' j', A i' j' ≤ C.val i' j' :=
    mem_filter.mpr ⟨mem_univ _, fun i' j' ↦ by simpa using entry_le_one hA i' j'⟩
  split_ifs with hS
  · exact Finset.inf'_induction (p := fun C : ConvexMatrix m n ↦ ∀ i' j', A i' j' ≤ C.val i' j')
      hS id (fun _ hx _ hy i' j' ↦ le_min (hx i' j') (hy i' j'))
      (fun _ hx ↦ (mem_filter.mp hx).2) i j
  · exact absurd ⟨⊤, htop⟩ hS

/-- Any convex matrix entrywise dominating `A` also dominates `convexHull A`. -/
theorem convexHull_le {A C : Matrix (Fin m) (Fin n) ℕ} (hAC : ∀ i j, A i j ≤ C i j)
    (hC : IsConvex C) (i : Fin m) (j : Fin n) : convexHull A i j ≤ C i j := by
  rw [convexHull_def]; dsimp only
  let _ : DecidablePred (fun X : ConvexMatrix m n ↦ ∀ i' j', A i' j' ≤ X.val i' j') := fun _ ↦
    @Fintype.decidableForallFintype (Fin m) _
      (fun _ ↦ @Fintype.decidableForallFintype (Fin n) _ (fun _ ↦ inferInstance) _) _
  have hmem : (⟨C, hC⟩ : ConvexMatrix m n) ∈
      univ.filter fun X : ConvexMatrix m n ↦ ∀ i' j', A i' j' ≤ X.val i' j' :=
    mem_filter.mpr ⟨mem_univ _, hAC⟩
  split_ifs with hS
  · exact Finset.inf'_le id hmem i j
  · exact absurd ⟨⟨C, hC⟩, hmem⟩ hS

/-- A convex matrix equals its own convex hull. -/
theorem convexHull_eq_self_of_isConvex {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A) :
    convexHull A = A := by
  ext i j; exact le_antisymm (convexHull_le (fun _ _ ↦ le_rfl) hA i j)
    (le_convexHull hA.isZeroOneValued i j)

/-- Convex hull is idempotent. -/
@[simp] theorem convexHull_idem (A : Matrix (Fin m) (Fin n) ℕ) :
    convexHull (convexHull A) = convexHull A :=
  convexHull_eq_self_of_isConvex (isConvex_convexHull A)

/-- Convex hull is monotone on `{0,1}`-valued matrices. -/
theorem convexHull_mono {A B : Matrix (Fin m) (Fin n) ℕ} (hAB : ∀ i j, A i j ≤ B i j)
    (hB : B.IsZeroOneValued) (i : Fin m) (j : Fin n) : convexHull A i j ≤ convexHull B i j :=
  convexHull_le (fun i' j' ↦ (hAB i' j').trans (le_convexHull hB i' j'))
    (isConvex_convexHull B) i j

/-- Theorem `\ref{th:lattice}`: `ConvexMatrix m n` is a lattice (and hence bounded lattice with
`instBoundedOrderConvexMatrix`), with join given by the meet of all convex upper bounds. -/
instance instLatticeConvexMatrix : Lattice (ConvexMatrix m n) :=
  { instSemilatticeInfConvexMatrix with
    sup := fun A B ↦ (univ.filter fun X : ConvexMatrix m n ↦ A ≤ X ∧ B ≤ X).inf'
      ⟨⊤, mem_filter.mpr ⟨mem_univ _, le_top, le_top⟩⟩ id
    le_sup_left := fun _ _ ↦ Finset.le_inf' _ _ fun _ hX ↦ (mem_filter.mp hX).2.1
    le_sup_right := fun _ _ ↦ Finset.le_inf' _ _ fun _ hX ↦ (mem_filter.mp hX).2.2
    sup_le := fun _ _ _ hAC hBC ↦ Finset.inf'_le id (mem_filter.mpr ⟨mem_univ _, hAC, hBC⟩) }

/-- The join `A ⊔ B` has underlying matrix equal to the convex hull of the entrywise max. -/
theorem ConvexMatrix.sup_val (A B : ConvexMatrix m n) :
    (A ⊔ B).val = convexHull (Matrix.of fun i j ↦ max (A.val i j) (B.val i j)) := by
  let M : Matrix (Fin m) (Fin n) ℕ := Matrix.of fun i j ↦ max (A.val i j) (B.val i j)
  have hM : M.IsZeroOneValued := fun i j ↦ by
    rcases A.isConvex.isZeroOneValued i j with ha | ha <;>
      rcases B.isConvex.isZeroOneValued i j with hb | hb <;> simp [M, ha, hb]
  let H : ConvexMatrix m n := ⟨convexHull M, isConvex_convexHull M⟩
  have hsupH : A ⊔ B ≤ H := sup_le
    (fun i j ↦ (le_max_left (A.val i j) (B.val i j)).trans (le_convexHull hM i j))
    (fun i j ↦ (le_max_right (A.val i j) (B.val i j)).trans (le_convexHull hM i j))
  have hMsup : ∀ i j, M i j ≤ (A ⊔ B).val i j := fun i j ↦
    max_le ((ConvexMatrix.le_iff A (A ⊔ B)).mp le_sup_left i j)
      ((ConvexMatrix.le_iff B (A ⊔ B)).mp le_sup_right i j)
  ext i j; exact le_antisymm (hsupH i j) (convexHull_le hMsup (A ⊔ B).isConvex i j)

/-- Convex-matrix join in terms of `IsConvex` proofs and `convexHull`. -/
theorem IsConvex.sup_eq_convexHull {A B : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsConvex A) (hB : IsConvex B) :
    (⟨A, hA⟩ ⊔ ⟨B, hB⟩ : ConvexMatrix m n).val =
      convexHull (Matrix.of fun i j ↦ max (A i j) (B i j)) :=
  ConvexMatrix.sup_val ⟨A, hA⟩ ⟨B, hB⟩

/-! ### 4. Entry updates, `1`-entry counts, and iterative convex closure -/

/-- Replace the entry of `A` at position `p = (i, j)` with `v`. -/
@[expose] def setEntry (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) (v : ℕ) :
    Matrix (Fin m) (Fin n) ℕ := Matrix.of fun i j ↦ if (i, j) = p then v else A i j

lemma setEntry_def (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) (v : ℕ) :
    setEntry A p v = Matrix.of fun i j ↦ if (i, j) = p then v else A i j := rfl

@[simp, grind =] lemma setEntry_apply (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n)
    (v : ℕ) (i : Fin m) (j : Fin n) :
    setEntry A p v i j = if (i, j) = p then v else A i j := rfl

lemma setEntry_apply_self (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) (v : ℕ) :
    setEntry A p v p.1 p.2 = v := by simp

lemma setEntry_apply_of_ne (A : Matrix (Fin m) (Fin n) ℕ) {p : Fin m × Fin n} (v : ℕ)
    {i : Fin m} {j : Fin n} (h : (i, j) ≠ p) : setEntry A p v i j = A i j := by simp [h]

@[simp] lemma setEntry_self (A : Matrix (Fin m) (Fin n) ℕ) (p : Fin m × Fin n) :
    setEntry A p (A p.1 p.2) = A := by
  ext i j; simp only [setEntry_apply]; split_ifs with h
  · rw [← h]
  · rfl

lemma isZeroOneValued_setEntry {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    (p : Fin m × Fin n) {v : ℕ} (hv : v = 0 ∨ v = 1) : (setEntry A p v).IsZeroOneValued := by
  intro i j; simp only [setEntry_apply]; split_ifs; exacts [hv, hA i j]

/-- Number of `1`-entries in a matrix `A : Matrix (Fin m) (Fin n) ℕ`. -/
@[expose] def onesCount (A : Matrix (Fin m) (Fin n) ℕ) : ℕ :=
  (univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card

lemma onesCount_def (A : Matrix (Fin m) (Fin n) ℕ) :
    onesCount A = (univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1).card := rfl

@[simp, grind =] lemma onesCount_zero : onesCount (0 : Matrix (Fin m) (Fin n) ℕ) = 0 := by
  simp [onesCount_def]

@[simp, grind =] lemma onesCount_allOnes : onesCount (allOnes m n) = m * n := by
  simp [onesCount_def]

lemma onesCount_le (A : Matrix (Fin m) (Fin n) ℕ) : onesCount A ≤ m * n := by
  simpa [onesCount_def] using card_le_univ (univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1)

lemma onesCount_eq_zero_iff {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued) :
    onesCount A = 0 ↔ A = 0 := by
  rw [onesCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [mem_univ, forall_true_left, Prod.forall]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ eq_zero_of_ne_one hA (h i j), fun h i j ↦ by simp [h]⟩

lemma onesCount_setEntry_zero_of_eq_one {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n}
    (hp : A p.1 p.2 = 1) : onesCount (setEntry A p 0) + 1 = onesCount A := by
  rw [onesCount_def, onesCount_def]
  have hfilt : (univ.filter fun q : Fin m × Fin n ↦ setEntry A p 0 q.1 q.2 = 1) =
      (univ.filter fun q : Fin m × Fin n ↦ A q.1 q.2 = 1).erase p := by
    ext q; simp only [mem_filter, mem_univ, true_and, mem_erase, setEntry_apply]
    by_cases hqp : q = p <;> simp [hqp]
  rw [hfilt]; exact Finset.card_erase_add_one (mem_filter.mpr ⟨mem_univ p, hp⟩)

lemma onesCount_setEntry_one_of_eq_zero {A : Matrix (Fin m) (Fin n) ℕ} {p : Fin m × Fin n}
    (hp : A p.1 p.2 = 0) : onesCount (setEntry A p 1) = onesCount A + 1 := by
  rw [onesCount_def, onesCount_def]
  have hfilt : (univ.filter fun q : Fin m × Fin n ↦ setEntry A p 1 q.1 q.2 = 1) =
      insert p (univ.filter fun q : Fin m × Fin n ↦ A q.1 q.2 = 1) := by
    ext q; simp only [mem_filter, mem_univ, true_and, mem_insert, setEntry_apply]
    by_cases hqp : q = p <;> simp [hqp]
  rw [hfilt]; exact Finset.card_insert_of_notMem (by simp [hp])

lemma onesCount_lt_of_isZeroOneValued {A B : Matrix (Fin m) (Fin n) ℕ}
    (hB : B.IsZeroOneValued) (hAB : ∀ i j, A i j ≤ B i j) (hne : A ≠ B) :
    onesCount A < onesCount B := by
  have hsub : (univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = 1) ⊆
      (univ.filter fun p : Fin m × Fin n ↦ B p.1 p.2 = 1) := by
    intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
    have := hAB p.1 p.2; have := entry_le_one hB p.1 p.2; omega
  have hex : ∃ i j, A i j ≠ B i j := by by_contra h; push Not at h; exact hne (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hex
  have hle := hAB i j
  have hb1 := entry_le_one hB i j
  have h01 : A i j = 0 ∧ B i j = 1 := by omega
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ?_)
  exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, h01.2⟩, by simp [h01.1]⟩

/-- Strict order on `ConvexMatrix m n` strictly increases the count of `1`-entries. -/
theorem onesCount_lt_of_lt {A B : ConvexMatrix m n} (h : A < B) :
    onesCount A.val < onesCount B.val :=
  onesCount_lt_of_isZeroOneValued B.isConvex.isZeroOneValued h.le fun heq ↦
    h.ne (ConvexMatrix.ext heq)

lemma onesCount_le_of_le {A B : ConvexMatrix m n} (h : A ≤ B) :
    onesCount A.val ≤ onesCount B.val := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (onesCount_lt_of_lt hlt).le

/-- One step of filling all `0`s strictly between two `1`s in the same row or column. -/
@[expose] def convexStep (A : Matrix (Fin m) (Fin n) ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦
    if A i j = 1 ∨ (∃ j₁ j₂ : Fin n, j₁ ≤ j ∧ j ≤ j₂ ∧ A i j₁ = 1 ∧ A i j₂ = 1) ∨
        (∃ i₁ i₂ : Fin m, i₁ ≤ i ∧ i ≤ i₂ ∧ A i₁ j = 1 ∧ A i₂ j = 1) then 1 else 0

lemma convexStep_def (A : Matrix (Fin m) (Fin n) ℕ) :
    convexStep A = Matrix.of fun i j ↦
      if A i j = 1 ∨ (∃ j₁ j₂ : Fin n, j₁ ≤ j ∧ j ≤ j₂ ∧ A i j₁ = 1 ∧ A i j₂ = 1) ∨
          (∃ i₁ i₂ : Fin m, i₁ ≤ i ∧ i ≤ i₂ ∧ A i₁ j = 1 ∧ A i₂ j = 1) then 1 else 0 := rfl

@[simp, grind =] lemma convexStep_apply (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) (j : Fin n) :
    convexStep A i j =
      if A i j = 1 ∨ (∃ j₁ j₂ : Fin n, j₁ ≤ j ∧ j ≤ j₂ ∧ A i j₁ = 1 ∧ A i j₂ = 1) ∨
          (∃ i₁ i₂ : Fin m, i₁ ≤ i ∧ i ≤ i₂ ∧ A i₁ j = 1 ∧ A i₂ j = 1) then 1 else 0 := rfl

theorem isZeroOneValued_convexStep (A : Matrix (Fin m) (Fin n) ℕ) :
    (convexStep A).IsZeroOneValued := fun i j ↦ by
  simp only [convexStep_apply]; split_ifs <;> simp

theorem le_convexStep {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    (i : Fin m) (j : Fin n) : A i j ≤ convexStep A i j := by
  rcases hA i j with h | h <;> simp [h]

theorem convexStep_le_of_isConvex {A C : Matrix (Fin m) (Fin n) ℕ}
    (hAC : ∀ i j, A i j ≤ C i j) (hC : IsConvex C) (i : Fin m) (j : Fin n) :
    convexStep A i j ≤ C i j := by
  simp only [convexStep_apply]
  split_ifs with h
  · have hC1 : ∀ i' j', A i' j' = 1 → C i' j' = 1 := fun i' j' ha ↦ by
      have := ha ▸ hAC i' j'; have := entry_le_one hC.isZeroOneValued i' j'; omega
    rcases h with ha | ⟨j₁, j₂, hj1, hj2, ha1, ha2⟩ | ⟨i₁, i₂, hi1, hi2, ha1, ha2⟩
    · simp [hC1 i j ha]
    · simp [hC.row_eq_one_of_le_of_le i hj1 hj2 (hC1 i j₁ ha1) (hC1 i j₂ ha2)]
    · simp [hC.col_eq_one_of_le_of_le j hi1 hi2 (hC1 i₁ j ha1) (hC1 i₂ j ha2)]
  · exact Nat.zero_le _

theorem convexStep_eq_self_iff {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued) :
    convexStep A = A ↔ IsConvex A := by
  constructor
  · intro h
    refine isConvex_mk hA (fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_) (fun j i₁ i₂ i₃ h12 h23 h1 h3 ↦ ?_)
    · have hc : convexStep A i j₂ = 1 := by
        simp only [convexStep_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
        exact Or.inr (Or.inl ⟨j₁, j₃, h12, h23, h1, h3⟩)
      rwa [h] at hc
    · have hc : convexStep A i₂ j = 1 := by
        simp only [convexStep_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
        exact Or.inr (Or.inr ⟨i₁, i₃, h12, h23, h1, h3⟩)
      rwa [h] at hc
  · intro hC; ext i j
    exact le_antisymm (convexStep_le_of_isConvex (fun _ _ ↦ le_rfl) hC i j) (le_convexStep hA i j)

/-- Iterating `convexStep` `m * n` times on a `{0,1}`-valued matrix yields its convex hull. -/
theorem iterate_convexStep_eq_convexHull {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued) :
    convexStep^[m * n] A = convexHull A := by
  have hzo : ∀ k, (convexStep^[k] A).IsZeroOneValued := fun k ↦ by
    induction k with
    | zero => exact hA
    | succ k _ => rw [Function.iterate_succ_apply']; exact isZeroOneValued_convexStep _
  have hle_step : ∀ k i j, A i j ≤ (convexStep^[k] A) i j := fun k ↦ by
    induction k with
    | zero => exact fun _ _ ↦ le_rfl
    | succ k ih =>
      intro i j; rw [Function.iterate_succ_apply']; exact (ih i j).trans (le_convexStep (hzo k) i j)
  have hle_hull : ∀ k i j, (convexStep^[k] A) i j ≤ convexHull A i j := fun k ↦ by
    induction k with
    | zero => exact le_convexHull hA
    | succ k ih =>
      intro i j; rw [Function.iterate_succ_apply']
      exact convexStep_le_of_isConvex ih (isConvex_convexHull A) i j
  have hfix : ∀ k t, IsConvex (convexStep^[k] A) → convexStep^[k + t] A = convexStep^[k] A := by
    intro k t hk; induction t with
    | zero => rfl
    | succ t ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply', ih, (convexStep_eq_self_iff (hzo k)).mpr hk]
  have hconv_mn : IsConvex (convexStep^[m * n] A) := by
    by_contra hnot
    have hnot_lt : ∀ k ≤ m * n, ¬ IsConvex (convexStep^[k] A) := fun k hk hck ↦ by
      have heq := hfix k (m * n - k) hck; rw [Nat.add_sub_cancel' hk] at heq; exact hnot (heq ▸ hck)
    have h1 : 1 ≤ onesCount A := by
      have h0 : ¬ IsConvex A := hnot_lt 0 (Nat.zero_le _)
      have ⟨i, j, hij⟩ : ∃ i : Fin m, ∃ j : Fin n, A i j = 1 := by
        by_contra hnone; push Not at hnone
        exact h0 (isConvex_mk hA (fun i j₁ _ _ _ _ h1 _ ↦ absurd h1 (hnone i j₁))
          (fun j i₁ _ _ _ _ h1 _ ↦ absurd h1 (hnone i₁ j)))
      exact Finset.card_pos.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩⟩
    have hgrow : ∀ k ≤ m * n, onesCount A + k ≤ onesCount (convexStep^[k] A) := fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt : onesCount (convexStep^[k] A) < onesCount (convexStep^[k + 1] A) := by
          rw [Function.iterate_succ_apply']
          refine onesCount_lt_of_isZeroOneValued (isZeroOneValued_convexStep _)
            (le_convexStep (hzo k)) fun heq ↦ hnot_lt k (Nat.le_of_succ_le hk)
              ((convexStep_eq_self_iff (hzo k)).mp heq.symm)
        have := ih (Nat.le_of_succ_le hk); omega
    have hbound := hgrow (m * n) le_rfl
    have hcard := onesCount_le (convexStep^[m * n] A)
    omega
  ext i j; exact le_antisymm (hle_hull (m * n) i j) (convexHull_le (hle_step (m * n)) hconv_mn i j)

/-! ### 5. Example `\ref{ex:closure}` -/

/-- The `4 × 4` matrix `A` in Example `\ref{ex:closure}`. -/
@[expose] def exClosureA : Matrix (Fin 4) (Fin 4) ℕ :=
  !![1, 1, 0, 0; 1, 0, 0, 1; 0, 0, 1, 1; 0, 0, 0, 0]

/-- The `4 × 4` convex closure $\overline{A}^c$ in Example `\ref{ex:closure}`. -/
@[expose] def exClosureRes : Matrix (Fin 4) (Fin 4) ℕ :=
  !![1, 1, 0, 0; 1, 1, 1, 1; 0, 0, 1, 1; 0, 0, 0, 0]

lemma exClosureA_isZeroOneValued : exClosureA.IsZeroOneValued := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> decide

lemma exClosureRes_isConvex : IsConvex exClosureRes := by decide

/-- One application of `convexStep` on `exClosureA` yields `exClosureRes`. -/
theorem convexStep_exClosureA : convexStep exClosureA = exClosureRes := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Example `\ref{ex:closure}`: `convexHull exClosureA = exClosureRes`. -/
theorem convexHull_exClosureA : convexHull exClosureA = exClosureRes := by
  ext i j
  apply le_antisymm
  · refine convexHull_le (fun i' j' ↦ ?_) exClosureRes_isConvex i j
    fin_cases i' <;> fin_cases j' <;> decide
  · rw [← convexStep_exClosureA]
    exact convexStep_le_of_isConvex (le_convexHull exClosureA_isZeroOneValued)
      (isConvex_convexHull exClosureA) i j

/-! ### 6. Non-distributivity of `(ConvexMatrix m n, ≤)` (lines 1122–1133) -/

/-- First `1 × 3` matrix `[1, 0, 0]` witnessing non-distributivity. -/
@[expose] def exNonDistribC1 : ConvexMatrix 1 3 := ⟨!![1, 0, 0], by decide⟩

/-- Second `1 × 3` matrix `[0, 1, 0]` witnessing non-distributivity. -/
@[expose] def exNonDistribC2 : ConvexMatrix 1 3 := ⟨!![0, 1, 0], by decide⟩

/-- Third `1 × 3` matrix `[0, 0, 1]` witnessing non-distributivity. -/
@[expose] def exNonDistribC3 : ConvexMatrix 1 3 := ⟨!![0, 0, 1], by decide⟩

/-- The `1 × 3` matrix `[1, 1, 0]` equal to `(C₁ ∨ C₂) ∧ (C₁ ∨ C₃)`. -/
@[expose] def exNonDistribRes : ConvexMatrix 1 3 := ⟨!![1, 1, 0], by decide⟩

theorem exNonDistrib_lhs :
    exNonDistribC1 ⊔ (exNonDistribC2 ⊓ exNonDistribC3) = exNonDistribC1 := by
  have h23 : exNonDistribC2 ⊓ exNonDistribC3 = ⊥ := by
    ext i j; fin_cases i; fin_cases j <;> simp [exNonDistribC2, exNonDistribC3]
  rw [h23, sup_bot_eq]

theorem exNonDistrib_rhs :
    (exNonDistribC1 ⊔ exNonDistribC2) ⊓ (exNonDistribC1 ⊔ exNonDistribC3) = exNonDistribRes := by
  have h12 : exNonDistribC1 ⊔ exNonDistribC2 = exNonDistribRes := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · intro i j; fin_cases i; fin_cases j <;> simp [exNonDistribC1, exNonDistribRes]
    · intro i j; fin_cases i; fin_cases j <;> simp [exNonDistribC2, exNonDistribRes]
    · intro i j; fin_cases i; fin_cases j
      · exact (ConvexMatrix.le_iff exNonDistribC1 _).mp le_sup_left 0 0
      · exact (ConvexMatrix.le_iff exNonDistribC2 _).mp le_sup_right 0 1
      · simp [exNonDistribRes]
  have h13 : exNonDistribC1 ⊔ exNonDistribC3 = ⊤ := by
    refine le_antisymm le_top fun i j ↦ ?_
    have h00 : (exNonDistribC1 ⊔ exNonDistribC3).val 0 0 = 1 :=
      ConvexMatrix.eq_one_of_le le_sup_left (by simp [exNonDistribC1])
    have h02 : (exNonDistribC1 ⊔ exNonDistribC3).val 0 2 = 1 :=
      ConvexMatrix.eq_one_of_le le_sup_right (by simp [exNonDistribC3])
    have h01 : (exNonDistribC1 ⊔ exNonDistribC3).val 0 1 = 1 :=
      (exNonDistribC1 ⊔ exNonDistribC3).isConvex.row_eq_one_of_le_of_le
        0 (by decide) (by decide) h00 h02
    fin_cases i; fin_cases j <;> simp [h00, h01, h02]
  rw [h12, h13, inf_top_eq]

theorem not_distrib_1x3 :
    exNonDistribC1 ⊔ (exNonDistribC2 ⊓ exNonDistribC3) ≠
      (exNonDistribC1 ⊔ exNonDistribC2) ⊓ (exNonDistribC1 ⊔ exNonDistribC3) := by
  rw [exNonDistrib_lhs, exNonDistrib_rhs]
  intro h; have h01 := congr_arg (fun C : ConvexMatrix 1 3 ↦ C.val 0 1) h
  simp [exNonDistribC1, exNonDistribRes] at h01

private def singleOneMatrix (m n : ℕ) (i₀ : Fin m) (j₀ : Fin n) : ConvexMatrix m n :=
  ⟨Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0, by
    have hzo : (Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0).IsZeroOneValued :=
      fun i j ↦ by simp only [Matrix.of_apply]; split_ifs <;> simp
    refine isConvex_mk hzo (fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_)
      (fun j i₁ i₂ i₃ h12 h23 h1 h3 ↦ ?_)
    · simp only [Matrix.of_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h1 h3 ⊢
      exact ⟨h1.1, le_antisymm (h23.trans h3.2.le) (h1.2.symm.le.trans h12)⟩
    · simp only [Matrix.of_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h1 h3 ⊢
      exact ⟨le_antisymm (h23.trans h3.1.le) (h1.1.symm.le.trans h12), h1.2⟩⟩

/-- For every `m ≥ 1` and `n ≥ 3`, `ConvexMatrix m n` fails the distributive law. -/
theorem not_distrib_of_ge {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ∃ C₁ C₂ C₃ : ConvexMatrix m n, C₁ ⊔ (C₂ ⊓ C₃) ≠ (C₁ ⊔ C₂) ⊓ (C₁ ⊔ C₃) := by
  let i₀ : Fin m := ⟨0, hm⟩; let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩; let j₂ : Fin n := ⟨2, by omega⟩
  refine ⟨singleOneMatrix m n i₀ j₀, singleOneMatrix m n i₀ j₁,
    singleOneMatrix m n i₀ j₂, fun heq ↦ ?_⟩
  have h23 : singleOneMatrix m n i₀ j₁ ⊓ singleOneMatrix m n i₀ j₂ = ⊥ := by
    ext i j
    simp only [ConvexMatrix.inf_val, interMatrix_apply, singleOneMatrix, Matrix.of_apply,
      ConvexMatrix.bot_val, Matrix.zero_apply]
    have hne : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; simp [j₁, j₂] at this
    by_cases h1 : i = i₀ ∧ j = j₁
    · simp [h1, hne]
    · simp [h1]
  have hL : (singleOneMatrix m n i₀ j₀ ⊔
      (singleOneMatrix m n i₀ j₁ ⊓ singleOneMatrix m n i₀ j₂)).val i₀ j₁ = 0 := by
    rw [h23, sup_bot_eq]; simp [singleOneMatrix, j₀, j₁]
  have hR1 : (singleOneMatrix m n i₀ j₀ ⊔ singleOneMatrix m n i₀ j₁).val i₀ j₁ = 1 :=
    ConvexMatrix.eq_one_of_le le_sup_right (by simp [singleOneMatrix])
  have hR2_0 : (singleOneMatrix m n i₀ j₀ ⊔ singleOneMatrix m n i₀ j₂).val i₀ j₀ = 1 :=
    ConvexMatrix.eq_one_of_le le_sup_left (by simp [singleOneMatrix])
  have hR2_2 : (singleOneMatrix m n i₀ j₀ ⊔ singleOneMatrix m n i₀ j₂).val i₀ j₂ = 1 :=
    ConvexMatrix.eq_one_of_le le_sup_right (by simp [singleOneMatrix])
  have hR2_1 : (singleOneMatrix m n i₀ j₀ ⊔ singleOneMatrix m n i₀ j₂).val i₀ j₁ = 1 :=
    (singleOneMatrix m n i₀ j₀ ⊔ singleOneMatrix m n i₀ j₂).isConvex.row_eq_one_of_le_of_le
      i₀ (Fin.le_def.mpr (Nat.zero_le 1)) (Fin.le_def.mpr (Nat.le_succ 1)) hR2_0 hR2_2
  have hR : ((singleOneMatrix m n i₀ j₀ ⊔ singleOneMatrix m n i₀ j₁) ⊓
      (singleOneMatrix m n i₀ j₀ ⊔ singleOneMatrix m n i₀ j₂)).val i₀ j₁ = 1 := by
    simp [hR1, hR2_1]
  have h01 := congr_arg (fun C : ConvexMatrix m n ↦ C.val i₀ j₁) heq; omega

/-- No `DistribLattice` structure on `ConvexMatrix m n` extends `instLatticeConvexMatrix` when
`m ≥ 1` and `n ≥ 3`. -/
theorem not_distribLattice_of_ge {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ¬ ∃ d : DistribLattice (ConvexMatrix m n), d.toLattice = instLatticeConvexMatrix := by
  rintro ⟨d, hd⟩; obtain ⟨C₁, C₂, C₃, hne⟩ := not_distrib_of_ge hm hn; apply hne
  have hsup : d.toSemilatticeSup = instLatticeConvexMatrix.toSemilatticeSup :=
    congrArg (@Lattice.toSemilatticeSup (ConvexMatrix m n)) hd
  have hinf : d.toSemilatticeInf = instSemilatticeInfConvexMatrix :=
    congrArg (@Lattice.toSemilatticeInf (ConvexMatrix m n)) hd
  have hdist := @sup_inf_left (ConvexMatrix m n) d C₁ C₂ C₃
  rw [hsup, hinf] at hdist; exact hdist

/-! ### 7. Covering relations and downward chains to `⊥` -/

/-- If `A ≤ B` in `ConvexMatrix m n` and `B` has one more `1`-entry than `A`, then `A ⋖ B`. -/
theorem covBy_of_onesCount_eq_succ {A B : ConvexMatrix m n} (hAB : A ≤ B)
    (hcard : onesCount B.val = onesCount A.val + 1) : A ⋖ B := by
  refine ⟨lt_of_le_of_ne hAB fun heq ↦ by rw [heq] at hcard; omega, fun C hAC hCB ↦ ?_⟩
  have := onesCount_lt_of_lt hAC; have := onesCount_lt_of_lt hCB; omega

/-- Removing a `1`-entry `(i₀, j₀)` with no `1` strictly west or north preserves convexity. -/
theorem isConvex_setEntry_zero_of_minimal {A : Matrix (Fin m) (Fin n) ℕ} (hA : IsConvex A)
    {i₀ : Fin m} {j₀ : Fin n} (hrow : ∀ j < j₀, A i₀ j ≠ 1) (hcol : ∀ i < i₀, A i j₀ ≠ 1) :
    IsConvex (setEntry A (i₀, j₀) 0) := by
  have hzo := isZeroOneValued_setEntry hA.isZeroOneValued (i₀, j₀) (Or.inl rfl)
  refine isConvex_mk hzo (fun i j₁ j₂ j₃ h12 h23 h1 h3 ↦ ?_) (fun j i₁ i₂ i₃ h12 h23 h1 h3 ↦ ?_)
  · simp only [setEntry_apply] at h1 h3 ⊢
    split_ifs with hmid
    · exfalso; rcases Prod.mk.inj hmid with ⟨hi0, hj0⟩
      have hne1 : j₁ ≠ j₀ := fun hj ↦ by simp [hi0, hj] at h1
      exact hrow j₁ (lt_of_le_of_ne (hj0 ▸ h12) hne1) (by simpa [hi0, hne1] using h1)
    · have ha1 : A i j₁ = 1 := by by_cases h : (i, j₁) = (i₀, j₀) <;> simp_all
      have ha3 : A i j₃ = 1 := by by_cases h : (i, j₃) = (i₀, j₀) <;> simp_all
      exact hA.row_eq_one_of_le_of_le i h12 h23 ha1 ha3
  · simp only [setEntry_apply] at h1 h3 ⊢
    split_ifs with hmid
    · exfalso; rcases Prod.mk.inj hmid with ⟨hi0, hj0⟩
      have hne1 : i₁ ≠ i₀ := fun hi ↦ by simp [hi, hj0] at h1
      exact hcol i₁ (lt_of_le_of_ne (hi0 ▸ h12) hne1) (by simpa [hj0, hne1] using h1)
    · have ha1 : A i₁ j = 1 := by by_cases h : (i₁, j) = (i₀, j₀) <;> simp_all
      have ha3 : A i₃ j = 1 := by by_cases h : (i₃, j) = (i₀, j₀) <;> simp_all
      exact hA.col_eq_one_of_le_of_le j h12 h23 ha1 ha3

/-- Removing the lexicographically smallest `1`-entry of `C ≠ ⊥` yields `C' ⋖ C`. -/
theorem exists_covBy_downward {C : ConvexMatrix m n} (hC : C ≠ ⊥) :
    ∃ C' : ConvexMatrix m n, C' ⋖ C ∧ onesCount C'.val + 1 = onesCount C.val := by
  let S : Finset (Fin m × Fin n) := univ.filter fun p ↦ C.val p.1 p.2 = 1
  have hS : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hC (ConvexMatrix.ext ((onesCount_eq_zero_iff C.isConvex.isZeroOneValued).mp
      (by simp [onesCount_def, S, h])))
  obtain ⟨p₀, hp₀, hmin⟩ := S.exists_min_image (fun p : Fin m × Fin n ↦ p.1.1 * n + p.2.1) hS
  have hrow : ∀ j < p₀.2, C.val p₀.1 j ≠ 1 := fun j hj hj1 ↦ by
    have hle := hmin (p₀.1, j) (mem_filter.mpr ⟨mem_univ _, hj1⟩); dsimp only at hle
    have : j.1 < p₀.2.1 := hj; omega
  have hcol : ∀ i < p₀.1, C.val i p₀.2 ≠ 1 := fun i hi hi1 ↦ by
    have hle := hmin (i, p₀.2) (mem_filter.mpr ⟨mem_univ _, hi1⟩); dsimp only at hle
    have : i.1 < p₀.1.1 := hi
    have hmul : (i.1 + 1) * n ≤ p₀.1.1 * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; have hp2 : p₀.2.1 < n := p₀.2.2; omega
  let C' : ConvexMatrix m n :=
    ⟨setEntry C.val p₀ 0, isConvex_setEntry_zero_of_minimal C.isConvex hrow hcol⟩
  have hle : C' ≤ C := fun i j ↦ by simp only [C', setEntry_apply]; split_ifs <;> omega
  have hcard := onesCount_setEntry_zero_of_eq_one (mem_filter.mp hp₀).2
  exact ⟨C', covBy_of_onesCount_eq_succ hle hcard.symm, hcard⟩

/-- Every convex matrix `C` has a descending `CovBy`-chain of length `onesCount C.val` to `⊥`. -/
theorem exists_covBy_chain_to_bot (C : ConvexMatrix m n) :
    ∃ f : ℕ → ConvexMatrix m n,
      f 0 = C ∧ f (onesCount C.val) = ⊥ ∧ ∀ k < onesCount C.val, f (k + 1) ⋖ f k := by
  have aux : ∀ k : ℕ, ∀ A : ConvexMatrix m n, onesCount A.val = k →
      ∃ f : ℕ → ConvexMatrix m n, f 0 = A ∧ f k = ⊥ ∧ ∀ j < k, f (j + 1) ⋖ f j := by
    intro k; induction k with
    | zero =>
      intro A hA
      exact ⟨fun _ ↦ ⊥,
        (ConvexMatrix.ext ((onesCount_eq_zero_iff A.isConvex.isZeroOneValued).mp hA)).symm,
        rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro A hA
      have hne : A ≠ ⊥ := fun h ↦ by rw [h, ConvexMatrix.bot_val, onesCount_zero] at hA; simp at hA
      obtain ⟨A', hcov, hcard⟩ := exists_covBy_downward hne
      have hA' : onesCount A'.val = k := by omega
      obtain ⟨g, hg0, hgk, hstep⟩ := ih A' hA'
      refine ⟨fun j ↦ match j with | 0 => A | j + 1 => g j, rfl, hgk, fun j hj ↦ ?_⟩
      cases j with
      | zero => simpa [hg0] using hcov
      | succ j => exact hstep j (Nat.succ_lt_succ_iff.mp hj)
  exact aux (onesCount C.val) C rfl

/-- Every convex matrix `C` has an ascending `CovBy`-chain of length `onesCount C.val` from `⊥`. -/
theorem exists_covBy_chain_from_bot (C : ConvexMatrix m n) :
    ∃ f : ℕ → ConvexMatrix m n,
      f 0 = ⊥ ∧ f (onesCount C.val) = C ∧ ∀ k < onesCount C.val, f k ⋖ f (k + 1) := by
  obtain ⟨g, hg0, hgn, hstep⟩ := exists_covBy_chain_to_bot C
  refine ⟨fun k ↦ g (onesCount C.val - k), by simpa using hgn, by simpa using hg0, fun k hk ↦ ?_⟩
  dsimp only
  have hsub : onesCount C.val - k = (onesCount C.val - (k + 1)) + 1 := by omega
  rw [hsub]; exact hstep (onesCount C.val - (k + 1)) (by omega)

end Papers.arxiv_2101_04148
