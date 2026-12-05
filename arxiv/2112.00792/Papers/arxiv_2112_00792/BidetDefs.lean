module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Sort
import Mathlib.GroupTheory.Perm.Sign

/-!
# Partitions, Tableaux, and Bideterminants
-/
public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Matrix

section BidetDefs

/-- The shape (list of row lengths) of a list of rows. -/
@[expose] def tabShape {α : Type*} (S : List (List α)) : List ℕ :=
  S.map List.length

theorem tabShape_def {α : Type*} (S : List (List α)) :
    tabShape S = S.map List.length := rfl

/-- The width of a tableau (length of its first row, or `0` if empty). -/
@[expose] def tabWidth {α : Type*} (S : List (List α)) : ℕ :=
  S.head?.map List.length |>.getD 0

theorem tabWidth_def {α : Type*} (S : List (List α)) :
    tabWidth S = (S.head?.map List.length |>.getD 0) := rfl

/-- A list of positive natural numbers in non-increasing order is a partition. -/
@[expose] def IsPartition (σ : List ℕ) : Prop :=
  σ.Pairwise (· ≥ ·) ∧ ∀ x ∈ σ, 0 < x

/-- Convert a partition `σ : List ℕ` into Mathlib's `YoungDiagram`. -/
@[expose] def shapeToYoungDiagram (σ : List ℕ) (hσ : IsPartition σ) : YoungDiagram :=
  YoungDiagram.ofRowLens σ (List.sortedGE_iff_pairwise.2 hσ.1)

/-- A tableau `S : List (List (Fin n))` is conjugate semistandard if its shape is a partition,
every row is strictly increasing, and every column is non-decreasing. -/
@[expose] def IsConjSemistandard {n : ℕ} (S : List (List (Fin n))) : Prop :=
  IsPartition (tabShape S) ∧
  (∀ r ∈ S, r.Pairwise (· < ·)) ∧
  ∀ (i₁ i₂ : ℕ) (h₁ : i₁ < S.length) (h₂ : i₂ < S.length), i₁ ≤ i₂ →
    ∀ (j : ℕ) (hj₁ : j < S[i₁].length) (hj₂ : j < S[i₂].length), S[i₁][j] ≤ S[i₂][j]

/-- A pair `(S, T)` of tableaux is a standard bitableau if they have the same shape and both `S`
and `T` are conjugate semistandard. -/
@[expose] def IsStandardBitableau {n m : ℕ} (S : List (List (Fin n)))
    (T : List (List (Fin m))) : Prop :=
  tabShape S = tabShape T ∧ IsConjSemistandard S ∧ IsConjSemistandard T

theorem IsStandardBitableau_def {n m : ℕ} (S : List (List (Fin n)))
    (T : List (List (Fin m))) :
    IsStandardBitableau S T ↔
      tabShape S = tabShape T ∧ IsConjSemistandard S ∧ IsConjSemistandard T := Iff.rfl

/-- The minor polynomial of a generic `n × m` matrix `X` on row list `a` and column list `b`
(or `0` if `a.length ≠ b.length`). -/
@[expose] noncomputable def rowMinor (R : Type*) [CommRing R] {n m : ℕ}
    (a : List (Fin n)) (b : List (Fin m)) : MvPolynomial (Fin n × Fin m) R :=
  if h : a.length = b.length then
    (Matrix.of fun (i j : Fin a.length) =>
      (MvPolynomial.X (a[i], b[j.cast h]) : MvPolynomial (Fin n × Fin m) R)).det
  else 0

theorem rowMinor_def (R : Type*) [CommRing R] {n m : ℕ}
    (a : List (Fin n)) (b : List (Fin m)) :
    rowMinor R a b =
      if h : a.length = b.length then
        (Matrix.of fun (i j : Fin a.length) =>
          (MvPolynomial.X (a[i], b[j.cast h]) : MvPolynomial (Fin n × Fin m) R)).det
      else 0 := rfl

/-- The bideterminant `(S | T)(X)` associated to a pair of row lists `S, T`. -/
@[expose] noncomputable def bidet (R : Type*) [CommRing R] {n m : ℕ}
    (S : List (List (Fin n))) (T : List (List (Fin m))) : MvPolynomial (Fin n × Fin m) R :=
  (List.zipWith (rowMinor R) S T).prod

theorem bidet_def (R : Type*) [CommRing R] {n m : ℕ}
    (S : List (List (Fin n))) (T : List (List (Fin m))) :
    bidet R S T = (List.zipWith (rowMinor R) S T).prod := rfl

@[simp]
theorem bidet_nil (R : Type*) [CommRing R] {n m : ℕ} :
    bidet R ([] : List (List (Fin n))) ([] : List (List (Fin m))) = 1 := rfl

@[simp]
theorem bidet_cons (R : Type*) [CommRing R] {n m : ℕ}
    (a : List (Fin n)) (S : List (List (Fin n))) (b : List (Fin m)) (T : List (List (Fin m))) :
    bidet R (a :: S) (b :: T) = rowMinor R a b * bidet R S T := rfl

theorem bidet_append (R : Type*) [CommRing R] {n m : ℕ}
    {S₁ S₂ : List (List (Fin n))} {T₁ T₂ : List (List (Fin m))}
    (h : S₁.length = T₁.length) :
    bidet R (S₁ ++ S₂) (T₁ ++ T₂) = bidet R S₁ T₁ * bidet R S₂ T₂ := by
  induction S₁ generalizing T₁ with
  | nil =>
    cases T₁ with
    | nil => simp
    | cons _ _ => simp at h
  | cons a S₁ ih =>
    cases T₁ with
    | nil => simp at h
    | cons b T₁ =>
      simp only [List.cons_append, bidet_cons, ih (Nat.succ.inj h), mul_assoc]

theorem map_rowMinor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n m : ℕ}
    (a : List (Fin n)) (b : List (Fin m)) :
    MvPolynomial.map f (rowMinor R a b) = rowMinor S a b := by
  unfold rowMinor
  split_ifs with h
  · rw [RingHom.map_det]
    congr 1
    ext i j
    simp
  · simp

theorem map_bidet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n m : ℕ}
    (A : List (List (Fin n))) (B : List (List (Fin m))) :
    MvPolynomial.map f (bidet R A B) = bidet S A B := by
  induction A generalizing B with
  | nil => cases B <;> simp [bidet]
  | cons a A ih =>
    cases B with
    | nil => simp [bidet]
    | cons b B => simp [bidet_cons, map_mul, map_rowMinor, ih]

/-- `rowMinor` vanishes if `a` has duplicate entries. -/
theorem rowMinor_eq_zero_of_not_nodup_left {R : Type*} [CommRing R] {n m : ℕ}
    {a : List (Fin n)} {b : List (Fin m)} (hnd : ¬ a.Nodup) :
    rowMinor R a b = 0 := by
  unfold rowMinor
  split_ifs with h
  · rw [List.nodup_iff_injective_getElem] at hnd
    unfold Function.Injective at hnd
    push Not at hnd
    rcases hnd with ⟨i, j, hEq, hne⟩
    refine Matrix.det_zero_of_row_eq (i := i) (j := j) hne ?_
    ext k
    simp [hEq]
  · rfl

/-- `rowMinor` vanishes if `b` has duplicate entries. -/
theorem rowMinor_eq_zero_of_not_nodup_right {R : Type*} [CommRing R] {n m : ℕ}
    {a : List (Fin n)} {b : List (Fin m)} (hnd : ¬ b.Nodup) :
    rowMinor R a b = 0 := by
  unfold rowMinor
  split_ifs with h
  · rw [List.nodup_iff_injective_getElem] at hnd
    unfold Function.Injective at hnd
    push Not at hnd
    rcases hnd with ⟨i, j, hEq, hne⟩
    refine Matrix.det_zero_of_column_eq (i := i.cast h.symm) (j := j.cast h.symm)
      (fun hfin => hne (Fin.ext (by simpa using congrArg Fin.val hfin))) ?_
    intro k
    simp [hEq]
  · rfl

/-- Sorting a nodup row `a` changes `rowMinor R a b` by a sign `±1`. -/
theorem rowMinor_mergeSort_left {R : Type*} [CommRing R] {n m : ℕ}
    (a : List (Fin n)) (b : List (Fin m)) (hnd : a.Nodup) :
    ∃ ε : ℤˣ, rowMinor R a b = (ε : ℤ) * rowMinor R (a.mergeSort (· ≤ ·)) b := by
  classical
  let a' := a.mergeSort (· ≤ ·)
  have hperm : a.Perm a' := (List.mergeSort_perm a (· ≤ ·)).symm
  have hlen : a.length = a'.length := hperm.length_eq
  unfold rowMinor
  by_cases h : a.length = b.length
  · have h' : a'.length = b.length := hlen.symm.trans h
    have hmem : ∀ i : Fin a.length, ∃ j : Fin a'.length, a'[j] = a[i] := by
      intro i
      have : a[i] ∈ a' := hperm.subset (List.getElem_mem _)
      rcases List.mem_iff_getElem.1 this with ⟨j, hj, hEq⟩
      exact ⟨⟨j, hj⟩, hEq⟩
    let f : Fin a.length → Fin a.length := fun i => ((hmem i).choose).cast hlen.symm
    have hf_eq : ∀ i, a'[(f i).cast hlen] = a[i] := fun i => (hmem i).choose_spec
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hEq
      have h1 : a[i₁] = a[i₂] := by
        rw [← hf_eq i₁, ← hf_eq i₂]
        exact congrArg (fun k : Fin a.length => a'[k.cast hlen]) hEq
      exact List.nodup_iff_injective_getElem.1 hnd h1
    let σ : Equiv.Perm (Fin a.length) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
    refine ⟨Equiv.Perm.sign σ, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
    let M' : Matrix (Fin a'.length) (Fin a'.length) (MvPolynomial (Fin n × Fin m) R) :=
      Matrix.of fun i j => MvPolynomial.X (a'[i], b[j.cast h'])
    have hsub : (Matrix.of fun i j : Fin a.length =>
        (MvPolynomial.X (a[i], b[j.cast h]) : MvPolynomial (Fin n × Fin m) R)) =
        (M'.submatrix (finCongr hlen) (finCongr hlen)).submatrix σ id := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, M', σ, Equiv.ofBijective_apply,
        finCongr_apply]
      have hfi : a'[(f i).cast hlen] = a[i] := hf_eq i
      simp only [hfi]
      rfl
    rw [hsub, Matrix.det_permute, Matrix.det_submatrix_equiv_self (finCongr hlen)]
  · have h' : a'.length ≠ b.length := fun hc => h (hlen.trans hc)
    refine ⟨1, ?_⟩
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
    simp

/-- Transposing the matrix `X ↦ Xᵀ` swaps `S` and `T` in `bidet`. -/
theorem rename_swap_rowMinor {R : Type*} [CommRing R] {n m : ℕ}
    (a : List (Fin n)) (b : List (Fin m)) :
    MvPolynomial.rename Prod.swap (rowMinor R a b) = rowMinor R b a := by
  unfold rowMinor
  by_cases h : a.length = b.length
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h.symm)]
    have hmap := RingHom.map_det
      (MvPolynomial.rename (R := R) (Prod.swap : Fin n × Fin m → _)).toRingHom
      (Matrix.of fun i j : Fin a.length =>
        (MvPolynomial.X (a[i], b[j.cast h]) : MvPolynomial (Fin n × Fin m) R))
    change (MvPolynomial.rename (R := R) Prod.swap).toRingHom _ = _
    rw [hmap]
    have hEq : (MvPolynomial.rename (R := R) Prod.swap).toRingHom.mapMatrix
        (Matrix.of fun i j : Fin a.length =>
          (MvPolynomial.X (a[i], b[j.cast h]) : MvPolynomial (Fin n × Fin m) R)) =
        ((Matrix.of fun i j : Fin b.length =>
          (MvPolynomial.X (b[i], a[j.cast h.symm]) : MvPolynomial (Fin m × Fin n) R))ᵀ).submatrix
            (finCongr h) (finCongr h) := by
      refine Matrix.ext fun i j => ?_
      simp [MvPolynomial.rename_X, Function.swap]
    rw [hEq, Matrix.det_submatrix_equiv_self (finCongr h), Matrix.det_transpose]
  · have h' : b.length ≠ a.length := Ne.symm h
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
    simp

theorem rename_swap_bidet {R : Type*} [CommRing R] {n m : ℕ}
    (S : List (List (Fin n))) (T : List (List (Fin m))) :
    MvPolynomial.rename Prod.swap (bidet R S T) = bidet R T S := by
  induction S generalizing T with
  | nil => cases T <;> simp [bidet]
  | cons a S ih =>
    cases T with
    | nil => simp [bidet]
    | cons b T => simp [bidet_cons, map_mul, rename_swap_rowMinor, ih]

/-- Sorting a nodup row `b` changes `rowMinor R a b` by a sign `±1`. -/
theorem rowMinor_mergeSort_right {R : Type*} [CommRing R] {n m : ℕ}
    (a : List (Fin n)) (b : List (Fin m)) (hnd : b.Nodup) :
    ∃ ε : ℤˣ, rowMinor R a b = (ε : ℤ) * rowMinor R a (b.mergeSort (· ≤ ·)) := by
  rcases rowMinor_mergeSort_left (R := R) b a hnd with ⟨ε, hε⟩
  refine ⟨ε, ?_⟩
  have h1 := congrArg (MvPolynomial.rename Prod.swap) hε
  simp only [rename_swap_rowMinor, map_mul, map_intCast] at h1
  exact h1

/-- A strictly sorted nodup list is pairwise `<`. -/
theorem pairwise_lt_mergeSort {α : Type*} [LinearOrder α] {l : List α} (hnd : l.Nodup) :
    (l.mergeSort (· ≤ ·)).Pairwise (· < ·) := by
  have hnd' : (l.mergeSort (· ≤ ·)).Nodup := (List.mergeSort_perm l (· ≤ ·)).nodup_iff.2 hnd
  have hle : (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) l
  rw [List.pairwise_iff_getElem] at hle ⊢
  have hinj := List.nodup_iff_injective_getElem.1 hnd'
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) fun hEq =>
    Nat.ne_of_lt hij (congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEq))

end BidetDefs

/-! ### Two-Row Straightening and Full Spanning Theorem (`thm:straightening`) -/

end Papers.arxiv_2112_00792
