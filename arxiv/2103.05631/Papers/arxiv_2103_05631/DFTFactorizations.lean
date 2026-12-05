module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2103_05631.Rigidity
public import Papers.arxiv_2103_05631.VMatrixDecomp

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Cyclic DFT Factorizations and Structural Row–Column Rigidity Lemmas

This module develops the exact algebraic factorizations of complex cyclic discrete Fourier
transform (DFT) and circulant matrices together with structural monotonicity lemmas for
`rowColumnRigidity`, all proved unconditionally under standard Lean axioms:

## Main definitions

* `omegaPow`, `dftMatrix`, `dftMatrixFin`, `circulantFin`: cyclic roots of unity, DFT matrices on
  `ZMod n` and `Fin n`, and `Fin n`-indexed circulant matrices.
* `zeroPadMatrix`: zero-padded embedding of a matrix along injective row and column maps.
* `raderBorder`, `raderVec`, `raderRowEmb`, `raderColEmb`: Rader's prime-order decomposition of
  `dftMatrixFin q`.

## Main results

* `rowColumnRigidity_add_le`, `rowColumnRigidity_submatrix_le`, `rowColumnRigidity_zeroPad_le`,
  `rowColumnRigidity_le_sub_half_rank`: subadditivity, submatrix monotonicity, zero-padding
  invariance, and universal row–column zeroing upper bound for `rowColumnRigidity`.
* `circulant_eq_dftMatrix_mul_diagonal`, `rowColumnRigidity_circulant_le_dftMatrix_sq`,
  `rowColumnRigidity_piKronecker_circulantFin_le`: DFT diagonalization of circulants and iterated
  Kronecker products of circulants.
* `rowColumnRigidity_dftMatrix_le_sq_of_two_mul_le`: Bluestein's identity and Toeplitz-to-circulant
  embedding giving $R_{\mathbb{C}}^{rc}(F_N, 2r) \le (R_{\mathbb{C}}^{rc}(F_M, r))^2$ for
  $M \ge 2N$.
* `rowColumnRigidity_dftMatrix_prod_eq_piKronecker`: Good–Thomas CRT factorization of `dftMatrix`
  for pairwise coprime moduli.
* `rowColumnRigidity_piKronecker_dftMatrixFin_mul_le`: one-step Cooley–Tukey factorization on
  iterated Kronecker products of DFT matrices.
* `dftMatrixFin_prime_eq_rader`: Rader's decomposition $F_q = R_q + \mathrm{zeroPad}(C_{q-1})$
  with $\mathrm{rank}(R_q) \le 2$.
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped BigOperators Kronecker Matrix

/-! ### 1. Structural `rowColumnRigidity` lemmas -/

section StructuralRigidity

/-- Subadditivity of `rowColumnRigidity` under matrix addition. -/
theorem rowColumnRigidity_add_le {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (A B : Matrix m n F) (r₁ r₂ : ℕ) :
    rowColumnRigidity (A + B) (r₁ + r₂) ≤ rowColumnRigidity A r₁ + rowColumnRigidity B r₂ := by
  obtain ⟨ZA, hZA_rk, hZA_supp⟩ := exists_rowColumnRigidity_witness A r₁
  obtain ⟨ZB, hZB_rk, hZB_supp⟩ := exists_rowColumnRigidity_witness B r₂
  have hrk : (A + B - (ZA + ZB)).rank ≤ r₁ + r₂ := by
    rw [show A + B - (ZA + ZB) = (A - ZA) + (B - ZB) by abel]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add hZA_rk hZB_rk)
  exact (rowColumnRigidity_le_of_rank_le hrk).trans
    ((maxRowColSupport_add_le ZA ZB).trans (Nat.add_le_add hZA_supp hZB_supp))

/-- Passing to a submatrix along injective row and column maps does not increase
`maxRowColSupport`. -/
theorem maxRowColSupport_submatrix_le {m₀ n₀ m n R : Type*}
    [Fintype m₀] [Fintype n₀] [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) {f : m₀ → m} {g : n₀ → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    maxRowColSupport (A.submatrix f g) ≤ maxRowColSupport A := by
  classical
  refine maxRowColSupport_le_iff.mpr ⟨fun i₀ ↦ ?_, fun j₀ ↦ ?_⟩
  · refine le_trans ?_ (rowSupportCard_le_maxRowColSupport A (f i₀))
    rw [rowSupportCard_eq_card_filter, rowSupportCard_eq_card_filter]
    refine Finset.card_le_card_of_injOn g ?_ (fun _ _ _ _ h ↦ hg h)
    intro j₀ hj₀
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hj₀)).2⟩)
  · refine le_trans ?_ (colSupportCard_le_maxRowColSupport A (g j₀))
    rw [colSupportCard_eq_card_filter, colSupportCard_eq_card_filter]
    refine Finset.card_le_card_of_injOn f ?_ (fun _ _ _ _ h ↦ hf h)
    intro i₀ hi₀
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hi₀)).2⟩)

/-- Passing to a submatrix along injective row and column maps does not increase
`rowColumnRigidity`. -/
theorem rowColumnRigidity_submatrix_le {m₀ n₀ m n F : Type*}
    [Fintype m₀] [Fintype n₀] [Fintype m] [Fintype n] [Field F]
    (A : Matrix m n F) {f : m₀ → m} {g : n₀ → n}
    (hf : Function.Injective f) (hg : Function.Injective g) (r : ℕ) :
    rowColumnRigidity (A.submatrix f g) r ≤ rowColumnRigidity A r := by
  obtain ⟨Z, hZ_rk, hZ_supp⟩ := exists_rowColumnRigidity_witness A r
  have hrk : (A.submatrix f g - Z.submatrix f g).rank ≤ r := by
    have hsub : A.submatrix f g - Z.submatrix f g = (A - Z).submatrix f g := by ext i j; rfl
    rw [hsub]
    exact (Matrix.rank_submatrix_le (A - Z) f g).trans hZ_rk
  exact (rowColumnRigidity_le_of_rank_le hrk).trans
    ((maxRowColSupport_submatrix_le Z hf hg).trans hZ_supp)

/-- Zero-padding a matrix `A : Matrix m₀ n₀ R` into `Matrix m n R` along embeddings `f : m₀ ↪ m`
and `g : n₀ ↪ n`. -/
noncomputable def zeroPadMatrix {m₀ n₀ m n R : Type*} [Zero R]
    (f : m₀ ↪ m) (g : n₀ ↪ n) (A : Matrix m₀ n₀ R) : Matrix m n R :=
  Matrix.of fun i j ↦
    @dite _ (∃ a, f a = i) (Classical.propDecidable _)
      (fun hi ↦ @dite _ (∃ b, g b = j) (Classical.propDecidable _)
        (fun hj ↦ A (Classical.choose hi) (Classical.choose hj))
        (fun _ ↦ 0))
      (fun _ ↦ 0)

@[simp]
theorem zeroPadMatrix_apply_emb {m₀ n₀ m n R : Type*} [Zero R]
    (f : m₀ ↪ m) (g : n₀ ↪ n) (A : Matrix m₀ n₀ R) (a : m₀) (b : n₀) :
    zeroPadMatrix f g A (f a) (g b) = A a b := by
  unfold zeroPadMatrix
  simp only [Matrix.of_apply]
  have hi : ∃ a', f a' = f a := ⟨a, rfl⟩
  have hj : ∃ b', g b' = g b := ⟨b, rfl⟩
  rw [dite_eq_left hi, dite_eq_left hj]
  have ha : Classical.choose hi = a := f.injective (Classical.choose_spec hi)
  have hb : Classical.choose hj = b := g.injective (Classical.choose_spec hj)
  rw [ha, hb]

theorem zeroPadMatrix_apply_of_not_mem_left {m₀ n₀ m n R : Type*} [Zero R]
    (f : m₀ ↪ m) (g : n₀ ↪ n) (A : Matrix m₀ n₀ R) {i : m} (hi : ¬ ∃ a, f a = i) (j : n) :
    zeroPadMatrix f g A i j = 0 := by
  unfold zeroPadMatrix
  simp only [Matrix.of_apply]
  exact dite_eq_right hi

theorem zeroPadMatrix_apply_of_not_mem_right {m₀ n₀ m n R : Type*} [Zero R]
    (f : m₀ ↪ m) (g : n₀ ↪ n) (A : Matrix m₀ n₀ R) (i : m) {j : n} (hj : ¬ ∃ b, g b = j) :
    zeroPadMatrix f g A i j = 0 := by
  unfold zeroPadMatrix
  simp only [Matrix.of_apply]
  by_cases hi : ∃ a, f a = i
  · rw [dite_eq_left hi, dite_eq_right hj]
  · exact dite_eq_right hi

theorem zeroPadMatrix_sub {m₀ n₀ m n R : Type*} [AddGroup R]
    (f : m₀ ↪ m) (g : n₀ ↪ n) (A B : Matrix m₀ n₀ R) :
    zeroPadMatrix f g A - zeroPadMatrix f g B = zeroPadMatrix f g (A - B) := by
  ext i j
  by_cases hi : ∃ a, f a = i
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : ∃ b, g b = j
    · obtain ⟨b, rfl⟩ := hj
      simp
    · simp [zeroPadMatrix_apply_of_not_mem_right _ _ _ _ hj]
  · simp [zeroPadMatrix_apply_of_not_mem_left _ _ _ hi]

theorem maxRowColSupport_zeroPadMatrix_le {m₀ n₀ m n R : Type*}
    [Fintype m₀] [Fintype n₀] [Fintype m] [Fintype n] [Zero R]
    (f : m₀ ↪ m) (g : n₀ ↪ n) (A : Matrix m₀ n₀ R) :
    maxRowColSupport (zeroPadMatrix f g A) ≤ maxRowColSupport A := by
  classical
  refine maxRowColSupport_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases hi : ∃ a, f a = i
    · obtain ⟨a, rfl⟩ := hi
      refine le_trans ?_ (rowSupportCard_le_maxRowColSupport A a)
      rw [rowSupportCard_eq_card_filter, rowSupportCard_eq_card_filter]
      have heq : (Finset.univ.filter fun j : n ↦ zeroPadMatrix f g A (f a) j ≠ 0).card =
          (Finset.univ.filter fun b : n₀ ↦ A a b ≠ 0).card := by
        refine (Finset.card_bij (fun b _ ↦ g b) ?_ ?_ ?_).symm
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, zeroPadMatrix_apply_emb] at hb ⊢
          exact hb
        · intro _ _ _ _ h; exact g.injective h
        · intro j hj
          have hjne : zeroPadMatrix f g A (f a) j ≠ 0 := (Finset.mem_filter.mp hj).2
          have hex : ∃ b, g b = j := by
            by_contra hno
            exact hjne (zeroPadMatrix_apply_of_not_mem_right f g A (f a) hno)
          obtain ⟨b, rfl⟩ := hex
          refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simpa using hjne
      exact heq.le
    · rw [rowSupportCard_eq_card_filter]
      have hemp : (Finset.univ.filter fun j : n ↦ zeroPadMatrix f g A i j ≠ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        simp [zeroPadMatrix_apply_of_not_mem_left f g A hi j]
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  · by_cases hj : ∃ b, g b = j
    · obtain ⟨b, rfl⟩ := hj
      refine le_trans ?_ (colSupportCard_le_maxRowColSupport A b)
      rw [colSupportCard_eq_card_filter, colSupportCard_eq_card_filter]
      have heq : (Finset.univ.filter fun i : m ↦ zeroPadMatrix f g A i (g b) ≠ 0).card =
          (Finset.univ.filter fun a : m₀ ↦ A a b ≠ 0).card := by
        refine (Finset.card_bij (fun a _ ↦ f a) ?_ ?_ ?_).symm
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, zeroPadMatrix_apply_emb] at ha ⊢
          exact ha
        · intro _ _ _ _ h; exact f.injective h
        · intro i hi
          have hine : zeroPadMatrix f g A i (g b) ≠ 0 := (Finset.mem_filter.mp hi).2
          have hex : ∃ a, f a = i := by
            by_contra hno
            exact hine (zeroPadMatrix_apply_of_not_mem_left f g A hno (g b))
          obtain ⟨a, rfl⟩ := hex
          refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simpa using hine
      exact heq.le
    · rw [colSupportCard_eq_card_filter]
      have hemp : (Finset.univ.filter fun i : m ↦ zeroPadMatrix f g A i j ≠ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        simp [zeroPadMatrix_apply_of_not_mem_right f g A i hj]
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _

theorem rank_zeroPadMatrix_le {m₀ n₀ m n F : Type*}
    [Fintype n₀] [Fintype n] [Field F]
    (f : m₀ ↪ m) (g : n₀ ↪ n) (A : Matrix m₀ n₀ F) :
    (zeroPadMatrix f g A).rank ≤ A.rank := by
  classical
  obtain ⟨U, V, hUV⟩ := A.exists_eq_mul_rank
  let U' : Matrix m (Fin A.rank) F := Matrix.of fun i t ↦
    if hi : ∃ a, f a = i then U (Classical.choose hi) t else 0
  let V' : Matrix (Fin A.rank) n F := Matrix.of fun t j ↦
    if hj : ∃ b, g b = j then V t (Classical.choose hj) else 0
  have hfac : zeroPadMatrix f g A = U' * V' := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : ∃ a, f a = i
    · obtain ⟨a, rfl⟩ := hi
      by_cases hj : ∃ b, g b = j
      · obtain ⟨b, rfl⟩ := hj
        have hmul : A a b = (U * V) a b := congrFun (congrFun hUV a) b
        rw [zeroPadMatrix_apply_emb, hmul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hi' : ∃ a', f a' = f a := ⟨a, rfl⟩
        have hj' : ∃ b', g b' = g b := ⟨b, rfl⟩
        simp only [U', V', Matrix.of_apply, dite_eq_left hi', dite_eq_left hj',
          f.injective (Classical.choose_spec hi'), g.injective (Classical.choose_spec hj')]
      · rw [zeroPadMatrix_apply_of_not_mem_right f g A (f a) hj]
        symm; refine Finset.sum_eq_zero fun t _ ↦ ?_
        simp [V', hj]
    · rw [zeroPadMatrix_apply_of_not_mem_left f g A hi j]
      symm; refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [U', hi]
  rw [hfac]
  exact (U'.rank_mul_le_left V').trans (U'.rank_le_card_width.trans_eq (Fintype.card_fin A.rank))

/-- Zero-padding a matrix does not increase its `rowColumnRigidity`. -/
theorem rowColumnRigidity_zeroPadMatrix_le {m₀ n₀ m n F : Type*}
    [Fintype m₀] [Fintype n₀] [Fintype m] [Fintype n] [Field F]
    (f : m₀ ↪ m) (g : n₀ ↪ n) (A : Matrix m₀ n₀ F) (r : ℕ) :
    rowColumnRigidity (zeroPadMatrix f g A) r ≤ rowColumnRigidity A r := by
  obtain ⟨Z, hZ_rk, hZ_supp⟩ := exists_rowColumnRigidity_witness A r
  have hrk : (zeroPadMatrix f g A - zeroPadMatrix f g Z).rank ≤ r := by
    rw [zeroPadMatrix_sub]
    exact (rank_zeroPadMatrix_le f g (A - Z)).trans hZ_rk
  exact (rowColumnRigidity_le_of_rank_le hrk).trans
    ((maxRowColSupport_zeroPadMatrix_le f g Z).trans hZ_supp)

/-- Iterated Kronecker product of zero-padded matrices is a zero-padded iterated Kronecker
product. -/
theorem piKronecker_zeroPadMatrix {k : ℕ} {d₀ d : Fin k → ℕ} {R : Type*} [CommSemiring R]
    (f g : ∀ i : Fin k, Fin (d₀ i) ↪ Fin (d i))
    (A : ∀ i : Fin k, Matrix (Fin (d₀ i)) (Fin (d₀ i)) R) :
    piKronecker (fun i ↦ zeroPadMatrix (f i) (g i) (A i)) =
      zeroPadMatrix
        ⟨fun x i ↦ f i (x i), fun _ _ h ↦ funext fun i ↦ (f i).injective (congrFun h i)⟩
        ⟨fun x i ↦ g i (x i), fun _ _ h ↦ funext fun i ↦ (g i).injective (congrFun h i)⟩
        (piKronecker A) := by
  let Femb : TupleIndex d₀ ↪ TupleIndex d :=
    ⟨fun x i ↦ f i (x i), fun x y h ↦ funext fun i ↦ (f i).injective (congrFun h i)⟩
  let Gemb : TupleIndex d₀ ↪ TupleIndex d :=
    ⟨fun x i ↦ g i (x i), fun x y h ↦ funext fun i ↦ (g i).injective (congrFun h i)⟩
  ext x y
  by_cases hx : ∃ a : TupleIndex d₀, Femb a = x
  · obtain ⟨a, rfl⟩ := hx
    by_cases hy : ∃ b : TupleIndex d₀, Gemb b = y
    · obtain ⟨b, rfl⟩ := hy
      rw [zeroPadMatrix_apply_emb, piKronecker_apply, piKronecker_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact zeroPadMatrix_apply_emb (f i) (g i) (A i) (a i) (b i)
    · rw [zeroPadMatrix_apply_of_not_mem_right Femb Gemb (piKronecker A) (Femb a) hy]
      have hmiss : ∃ i : Fin k, ¬ ∃ b₀ : Fin (d₀ i), g i b₀ = y i := by
        by_contra hall
        push Not at hall
        exact hy ⟨fun i ↦ Classical.choose (hall i), funext fun i ↦ Classical.choose_spec (hall i)⟩
      obtain ⟨i₀, hi₀⟩ := hmiss
      rw [piKronecker_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (zeroPadMatrix_apply_of_not_mem_right (f i₀) (g i₀) (A i₀) _ hi₀)
  · rw [zeroPadMatrix_apply_of_not_mem_left Femb Gemb (piKronecker A) hx y]
    have hmiss : ∃ i : Fin k, ¬ ∃ a₀ : Fin (d₀ i), f i a₀ = x i := by
      by_contra hall
      push Not at hall
      exact hx ⟨fun i ↦ Classical.choose (hall i), funext fun i ↦ Classical.choose_spec (hall i)⟩
    obtain ⟨i₀, hi₀⟩ := hmiss
    rw [piKronecker_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (zeroPadMatrix_apply_of_not_mem_left (f i₀) (g i₀) (A i₀) hi₀ _)

/-- Universal row–column zeroing upper bound: for any square `d × d` matrix `A` and any target
rank `r`, `rowColumnRigidity A r ≤ d - r / 2` (by matching `r / 2` full rows and `r / 2` full
columns with a rank-`≤ r` matrix). -/
theorem rowColumnRigidity_le_card_sub_half {n F : Type*} [Fintype n] [Field F]
    (A : Matrix n n F) (r : ℕ) :
    rowColumnRigidity A r ≤ Fintype.card n - r / 2 := by
  classical
  set d := Fintype.card n
  set t := min (r / 2) d
  let e : n ≃ Fin d := Fintype.equivFin n
  let S : Finset n := Finset.univ.filter fun i ↦ (e i).val < t
  have hS_card : S.card = t := by
    have hbij : S.card = (Finset.univ.filter fun j : Fin d ↦ j.val < t).card := by
      refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro _ _ _ _ h; exact e.injective h
      · intro j hj
        refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
        simpa using (Finset.mem_filter.mp hj).2
    rw [hbij]
    have hcard_fin : (Finset.univ.filter fun j : Fin d ↦ j.val < t).card =
      (Finset.range t).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro k hk
        have hkt : k < t := Finset.mem_range.mp hk
        have hkd : k < d := lt_of_lt_of_le hkt (min_le_right _ _)
        exact ⟨⟨k, hkd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩, rfl⟩
    rw [hcard_fin, Finset.card_range]
  -- L₁ matches A on S × univ; L₂ matches (A - L₁) on univ × S; Z = A - (L₁ + L₂) vanishes on S ×
  -- univ ∪ univ × S
  let L₁ : Matrix n n F := Matrix.of fun i j ↦ if i ∈ S then A i j else 0
  let L₂ : Matrix n n F := Matrix.of fun i j ↦ if j ∈ S then (A - L₁) i j else 0
  let Z : Matrix n n F := A - (L₁ + L₂)
  have hL₁_rk : L₁.rank ≤ t := by
    let eS := S.equivFin
    let U : Matrix n (Fin S.card) F := Matrix.of fun i k ↦ if h : i ∈ S then
      if eS ⟨i, h⟩ = k then 1 else 0 else 0
    let V : Matrix (Fin S.card) n F := Matrix.of fun k j ↦ A (eS.symm k).1 j
    have hfac : L₁ = U * V := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases hi : i ∈ S
      · simp only [L₁, Matrix.of_apply, hi, ite_true]
        rw [Finset.sum_eq_single (eS ⟨i, hi⟩)]
        · simp [U, V, hi]
        · intro k _ hk; simp [U, hi, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [L₁, Matrix.of_apply, hi, ite_false]
        symm; exact Finset.sum_eq_zero fun k _ ↦ by simp [U, hi]
    rw [hfac, ← hS_card]
    exact (U.rank_mul_le_left V).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin S.card))
  have hL₂_rk : L₂.rank ≤ t := by
    let eS := S.equivFin
    let U : Matrix n (Fin S.card) F := Matrix.of fun i k ↦ (A - L₁) i (eS.symm k).1
    let V : Matrix (Fin S.card) n F := Matrix.of fun k j ↦ if h : j ∈ S then
      if eS ⟨j, h⟩ = k then 1 else 0 else 0
    have hfac : L₂ = U * V := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases hj : j ∈ S
      · simp only [L₂, Matrix.of_apply, hj, ite_true]
        rw [Finset.sum_eq_single (eS ⟨j, hj⟩)]
        · simp [U, V, hj]
        · intro k _ hk; simp [V, hj, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [L₂, Matrix.of_apply, hj, ite_false]
        symm; exact Finset.sum_eq_zero fun k _ ↦ by simp [V, hj]
    rw [hfac, ← hS_card]
    exact (U.rank_mul_le_left V).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin S.card))
  have hrk : (A - Z).rank ≤ r := by
    have hAZ : A - Z = L₁ + L₂ := sub_sub_cancel A (L₁ + L₂)
    rw [hAZ]
    refine (Matrix.rank_add_le L₁ L₂).trans ?_
    have : t + t ≤ r := by
      have : t ≤ r / 2 := min_le_left _ _
      omega
    omega
  have hZ_zero : ∀ i j : n, i ∈ S ∨ j ∈ S → Z i j = 0 := by
    intro i j hij
    simp only [Z, L₁, L₂, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
    rcases hij with hi | hj
    · by_cases hj' : j ∈ S <;> simp [hi, hj']
    · by_cases hi' : i ∈ S <;> simp [hi', hj]
  have hsupp : maxRowColSupport Z ≤ d - r / 2 := by
    have hdt : d - t = d - r / 2 := by
      dsimp only [t]
      omega
    rw [← hdt]
    refine maxRowColSupport_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [rowSupportCard_eq_card_filter]
      have hsub : (Finset.univ.filter fun j : n ↦ Z i j ≠ 0) ⊆ Finset.univ \ S := by
        intro j hj
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hjS ↦ ?_⟩
        exact (Finset.mem_filter.mp hj).2 (hZ_zero i j (Or.inr hjS))
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, hS_card])
    · rw [colSupportCard_eq_card_filter]
      have hsub : (Finset.univ.filter fun i : n ↦ Z i j ≠ 0) ⊆ Finset.univ \ S := by
        intro i hi
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiS ↦ ?_⟩
        exact (Finset.mem_filter.mp hi).2 (hZ_zero i j (Or.inl hiS))
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, hS_card])
  exact (rowColumnRigidity_le_of_rank_le hrk).trans hsupp

end StructuralRigidity

/-! ### 2. Cyclic roots of unity, DFT matrices, and circulant diagonalization -/

section DFTAndCirculant

/-- The complex cyclic character `t ↦ exp(2 π i * t.val / n)` on `ZMod n`. -/
noncomputable def omegaPow (n : ℕ) (t : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (n : ℂ))

theorem omegaPow_zero (n : ℕ) : omegaPow n 0 = 1 := by
  simp [omegaPow]

theorem omegaPow_natCast (n : ℕ) [NeZero n] (m : ℕ) :
    omegaPow n (m : ZMod n) = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) := by
  unfold omegaPow
  rw [ZMod.val_natCast]
  have hdiv : (m : ℂ) = ((m % n : ℕ) : ℂ) + ((m / n : ℕ) : ℂ) * (n : ℂ) := by
    have h1 : m % n + n * (m / n) = m := Nat.mod_add_div m n
    have h1c : ((m % n + n * (m / n) : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast h1
    push_cast at h1c
    linear_combination -h1c
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hexp : 2 * ↑Real.pi * Complex.I * (m : ℂ) / (n : ℂ) =
      2 * ↑Real.pi * Complex.I * ((m % n : ℕ) : ℂ) / (n : ℂ) +
        ((m / n : ℕ) : ℤ) * (2 * ↑Real.pi * Complex.I) := by
    rw [hdiv, Int.cast_natCast]
    field_simp [hn]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem omegaPow_add (n : ℕ) [NeZero n] (a b : ZMod n) :
    omegaPow n (a + b) = omegaPow n a * omegaPow n b := by
  have hab : a + b = ((a.val + b.val : ℕ) : ZMod n) := by simp
  rw [hab, omegaPow_natCast]
  unfold omegaPow
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem omegaPow_neg (n : ℕ) [NeZero n] (a : ZMod n) :
    omegaPow n (-a) = star (omegaPow n a) := by
  have h1 : omegaPow n (-a) * omegaPow n a = 1 := by
    rw [← omegaPow_add, neg_add_cancel, omegaPow_zero]
  have hstar : star (omegaPow n a) =
    Complex.exp (-(2 * Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ))) := by
    unfold omegaPow
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h2 : Complex.exp (-(2 * Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ))) * omegaPow n a =
    1 := by
    unfold omegaPow
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hne : omegaPow n a ≠ 0 := Complex.exp_ne_zero _
  rw [hstar]
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

theorem omegaPow_eq_one_iff (n : ℕ) [NeZero n] (a : ZMod n) :
    omegaPow n a = 1 ↔ a = 0 := by
  constructor
  · intro h
    unfold omegaPow at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne') Complex.I_ne_zero
    have hfrac : ((a.val : ℂ) / (n : ℂ)) = (k : ℂ) := by
      have h1 : (2 * ↑Real.pi * Complex.I) * ((a.val : ℂ) / (n : ℂ)) =
          (2 * ↑Real.pi * Complex.I) * (k : ℂ) := by
        calc (2 * ↑Real.pi * Complex.I) * ((a.val : ℂ) / (n : ℂ))
            = 2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ) := by ring
          _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
          _ = (2 * ↑Real.pi * Complex.I) * (k : ℂ) := by ring
      exact mul_left_cancel₀ hpi h1
    have hre : (a.val : ℝ) / (n : ℝ) = (k : ℝ) :=
      Complex.ofReal_inj.mp (by push_cast; exact hfrac)
    have hlt : a.val < n := ZMod.val_lt a
    have h0 : (0 : ℝ) ≤ (a.val : ℝ) / (n : ℝ) := by positivity
    have h1 : (a.val : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hlt)
    have hk0 : k = 0 := by
      have hk0_ge : (0 : ℝ) ≤ (k : ℝ) := by linarith
      have hk1_lt : (k : ℝ) < 1 := by linarith
      have hk0_int : (0 : ℤ) ≤ k := by exact_mod_cast hk0_ge
      have hk1_int : k < 1 := by exact_mod_cast hk1_lt
      omega
    subst hk0
    simp only [Int.cast_zero] at hre
    have hav : a.val = 0 := by
      have : (a.val : ℝ) = 0 := (div_eq_zero_iff.mp hre).resolve_right hn_pos.ne'
      exact_mod_cast this
    exact (ZMod.val_eq_zero a).mp hav
  · rintro rfl; exact omegaPow_zero n

/-- Character orthogonality on `ZMod n`. -/
theorem sum_omegaPow_mul (n : ℕ) [NeZero n] (a : ZMod n) :
    ∑ t : ZMod n, omegaPow n (a * t) = if a = 0 then (n : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [omegaPow_zero]
  · rw [ite_eq_right ha]
    set S := ∑ t : ZMod n, omegaPow n (a * t)
    have hshift : S = omegaPow n a * S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      calc ∑ t : ZMod n, omegaPow n (a * t)
          = ∑ t : ZMod n, omegaPow n (a * (t + 1)) :=
            (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun t ↦ omegaPow n (a * t)).symm
        _ = ∑ t : ZMod n, omegaPow n a * omegaPow n (a * t) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [mul_add, mul_one, omegaPow_add, mul_comm]
    have hfac : (1 - omegaPow n a) * S = 0 := by linear_combination hshift
    have hne : 1 - omegaPow n a ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (mt (omegaPow_eq_one_iff n a).mp ha))
    exact (mul_eq_zero.mp hfac).resolve_left hne

/-- The cyclic DFT matrix `F_n` on `ZMod n`: `(dftMatrix n) x y = exp(2 π i * (x * y) / n)`. -/
noncomputable def dftMatrix (n : ℕ) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun x y ↦ omegaPow n (x * y)

@[simp]
theorem dftMatrix_apply (n : ℕ) (x y : ZMod n) :
    dftMatrix n x y = omegaPow n (x * y) := by
  unfold dftMatrix; rfl

/-- Canonical equivalence `Fin n ≃ ZMod n` for `[NeZero n]`. -/
def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
  right_inv x := ZMod.natCast_zmod_val x

/-- `Fin n`-indexed cyclic DFT matrix. -/
noncomputable def dftMatrixFin (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ Complex.exp (2 * Real.pi * Complex.I * ((i.val * j.val : ℕ) : ℂ) / (n : ℂ))

theorem dftMatrixFin_eq_reindex (n : ℕ) [NeZero n] :
    dftMatrixFin n = Matrix.reindex (finEquivZMod n).symm (finEquivZMod n).symm (dftMatrix n) := by
  ext i j
  simp only [dftMatrixFin, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    dftMatrix_apply, Matrix.of_apply, finEquivZMod, Equiv.coe_fn_mk]
  rw [← Nat.cast_mul, omegaPow_natCast]

/-- `Fin n`-indexed circulant matrix built from `w : ZMod n → ℂ`. -/
noncomputable def circulantFin {n : ℕ} [NeZero n] (w : ZMod n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex (finEquivZMod n).symm (finEquivZMod n).symm (Matrix.circulant w)

theorem dftMatrix_conjTranspose_eq_reindex (n : ℕ) [NeZero n] :
    (dftMatrix n)ᴴ = Matrix.reindex (Equiv.neg (ZMod n)) (Equiv.refl (ZMod n)) (dftMatrix n) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    dftMatrix_apply, Equiv.neg_symm, Equiv.neg_apply, Equiv.refl_symm, Equiv.refl_apply,
    neg_mul, mul_comm y x]
  exact (omegaPow_neg n (x * y)).symm

/-- Exact diagonalization of any cyclic circulant matrix over `ℂ` via `dftMatrix n`. -/
theorem circulant_eq_dftMatrix_mul_diagonal (n : ℕ) [NeZero n] (w : ZMod n → ℂ) :
    Matrix.circulant w =
      ((n : ℂ)⁻¹) • (dftMatrix n *
        Matrix.diagonal (fun k : ZMod n ↦ ∑ t : ZMod n, w t * omegaPow n (-(k * t))) *
        (dftMatrix n)ᴴ) := by
  ext x y
  rw [Matrix.circulant_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, dftMatrix_apply, smul_eq_mul]
  have hsum : (∑ k : ZMod n,
      (omegaPow n (x * k) * ∑ t : ZMod n, w t * omegaPow n (-(k * t))) *
        star (omegaPow n (y * k))) =
      (n : ℂ) * w (x - y) := by
    have hrew : ∀ k : ZMod n,
        (omegaPow n (x * k) * ∑ t : ZMod n, w t * omegaPow n (-(k * t))) *
          star (omegaPow n (y * k)) =
        ∑ t : ZMod n, w t * omegaPow n ((x - y - t) * k) := by
      intro k
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← omegaPow_neg n (y * k)]
      have hmul : omegaPow n (x * k) * (w t * omegaPow n (-(k * t))) * omegaPow n (-(y * k)) =
          w t * (omegaPow n (x * k) * omegaPow n (-(k * t)) * omegaPow n (-(y * k))) := by ring
      rw [hmul, ← omegaPow_add, ← omegaPow_add]
      congr 2
      ring
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hinner : ∀ t : ZMod n,
        ∑ k : ZMod n, w t * omegaPow n ((x - y - t) * k) =
          if t = x - y then (n : ℂ) * w t else 0 := by
      intro t
      rw [← Finset.mul_sum, sum_omegaPow_mul]
      have hiff : x - y - t = 0 ↔ t = x - y := by
        rw [sub_eq_zero, eq_comm]
      by_cases ht : t = x - y
      · simp [ht, mul_comm]
      · simp [ht, mt hiff.mp ht]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ (x - y)]
    simp
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul]

/-- Row–column rigidity of any `ZMod n` circulant matrix is bounded by the square of the
row–column rigidity of `dftMatrix n`. -/
theorem rowColumnRigidity_circulant_le_dftMatrix_sq (n : ℕ) [NeZero n] (w : ZMod n → ℂ) (r : ℕ) :
    rowColumnRigidity (Matrix.circulant w) (2 * r) ≤ (rowColumnRigidity (dftMatrix n) r) ^ 2 := by
  rw [circulant_eq_dftMatrix_mul_diagonal n w]
  refine (rowColumnRigidity_smul_le _ _ _).trans ?_
  rw [Matrix.mul_assoc, two_mul]
  refine (rowColumnRigidity_mul_le _ _ r r).trans ?_
  have hright : rowColumnRigidity
      (Matrix.diagonal (fun k : ZMod n ↦ ∑ t : ZMod n, w t * omegaPow n (-(k * t))) *
        (dftMatrix n)ᴴ) r ≤ rowColumnRigidity (dftMatrix n) r := by
    refine (rowColumnRigidity_mul_monomial_left
      (PaperLib.Matrix.isMonomialMatrix_diagonal _) _ r).trans ?_
    rw [dftMatrix_conjTranspose_eq_reindex, rowColumnRigidity_reindex]
  rw [sq]
  exact Nat.mul_le_mul_left _ hright

/-- Row–column rigidity of an iterated Kronecker product of circulant matrices is bounded by the
square of the row–column rigidity of the corresponding iterated Kronecker product of DFT
matrices. -/
theorem rowColumnRigidity_piKronecker_circulantFin_le {m : ℕ} {n : Fin m → ℕ}
    [∀ j, NeZero (n j)] (w : ∀ j : Fin m, ZMod (n j) → ℂ) (r : ℕ) :
    rowColumnRigidity (piKronecker fun j ↦ circulantFin (w j)) (2 * r) ≤
      (rowColumnRigidity (piKronecker fun j ↦ dftMatrixFin (n j)) r) ^ 2 := by
  let d : ∀ j : Fin m, Fin (n j) → ℂ := fun j k ↦
    ∑ t : ZMod (n j), w j t * omegaPow (n j) (-(finEquivZMod (n j) k * t))
  let F : ∀ j : Fin m, Matrix (Fin (n j)) (Fin (n j)) ℂ := fun j ↦ dftMatrixFin (n j)
  let c : ℂ := ∏ j : Fin m, ((n j : ℂ)⁻¹)
  have hfac_j : ∀ j : Fin m,
      circulantFin (w j) = ((n j : ℂ)⁻¹) • (F j * Matrix.diagonal (d j) * (F j)ᴴ) := by
    intro j
    unfold circulantFin
    rw [circulant_eq_dftMatrix_mul_diagonal (n j) (w j)]
    ext a b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.mul_apply]
    simp only [Equiv.symm_symm, Matrix.mul_diagonal, Matrix.conjTranspose_apply, F,
      dftMatrixFin_eq_reindex, Matrix.reindex_apply, Matrix.submatrix_apply, d, smul_eq_mul]
    congr 1
    exact (Equiv.sum_comp (finEquivZMod (n j)) _).symm
  have hpi : piKronecker (fun j ↦ circulantFin (w j)) =
      c • (piKronecker F * piKronecker (fun j ↦ Matrix.diagonal (d j)) *
        piKronecker (fun j ↦ (F j)ᴴ)) := by
    rw [piKronecker_mul, piKronecker_mul]
    ext x y
    simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, c, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hfac_j j]
    simp [Matrix.smul_apply, smul_eq_mul]
  rw [hpi]
  refine (rowColumnRigidity_smul_le c _ _).trans ?_
  rw [Matrix.mul_assoc, two_mul]
  refine (rowColumnRigidity_mul_le _ _ r r).trans ?_
  have hdiag : IsMonomialMatrix (piKronecker fun j ↦ Matrix.diagonal (d j)) :=
    isMonomialMatrix_piKronecker fun j ↦ PaperLib.Matrix.isMonomialMatrix_diagonal (d j)
  have hright : rowColumnRigidity
      (piKronecker (fun j ↦ Matrix.diagonal (d j)) * piKronecker (fun j ↦ (F j)ᴴ)) r ≤
      rowColumnRigidity (piKronecker F) r := by
    refine (rowColumnRigidity_mul_monomial_left hdiag _ r).trans ?_
    let negFin : ∀ j : Fin m, Equiv.Perm (Fin (n j)) := fun j ↦
      (finEquivZMod (n j)).trans ((Equiv.neg (ZMod (n j))).trans (finEquivZMod (n j)).symm)
    let eRow : Equiv.Perm (TupleIndex n) := Equiv.piCongrRight negFin
    have hconj : piKronecker (fun j ↦ (F j)ᴴ) =
        Matrix.reindex eRow (Equiv.refl (TupleIndex n)) (piKronecker F) := by
      ext x y
      simp only [piKronecker_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hFj : (F j)ᴴ (x j) (y j) =
          (Matrix.reindex (negFin j) (Equiv.refl (Fin (n j))) (F j)) (x j) (y j) := by
        simp only [F, dftMatrixFin_eq_reindex, Matrix.conjTranspose_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply, negFin,
          Equiv.symm_trans_apply, Equiv.neg_symm, Equiv.neg_apply, Equiv.apply_symm_apply,
          dftMatrix_apply]
        rw [← omegaPow_neg, neg_mul, mul_comm]
      simpa [eRow] using hFj
    rw [hconj, rowColumnRigidity_reindex]
  rw [sq]
  exact Nat.mul_le_mul_left _ hright

end DFTAndCirculant

/-! ### 3. Bluestein's identity and Toeplitz-to-circulant embedding -/

section Bluestein

/-- **Bluestein's identity and Toeplitz-to-circulant embedding**: for any `N ≥ 1` and `M ≥ 2 * N`,
$$R_{\mathbb{C}}^{rc}(F_N, 2 r) \le \left(R_{\mathbb{C}}^{rc}(F_M, r)\right)^2.$$ -/
theorem rowColumnRigidity_dftMatrix_le_sq_of_two_mul_le {N M : ℕ} [NeZero N] [NeZero M]
    (hNM : 2 * N ≤ M) (r : ℕ) :
    rowColumnRigidity (dftMatrix N) (2 * r) ≤ (rowColumnRigidity (dftMatrix M) r) ^ 2 := by
  let diagVec : ZMod N → ℂ := fun x ↦
    Complex.exp (Real.pi * Complex.I * (x.val : ℂ) ^ 2 / (N : ℂ))
  let T : Matrix (ZMod N) (ZMod N) ℂ := Matrix.of fun x y ↦
    Complex.exp (-Real.pi * Complex.I * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℂ) ^ 2 / (N : ℂ))
  have hblue : dftMatrix N = Matrix.diagonal diagVec * T * Matrix.diagonal diagVec := by
    ext x y
    simp only [dftMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, T, Matrix.of_apply,
      diagVec]
    have hxy : omegaPow N (x * y) =
        Complex.exp (2 * Real.pi * Complex.I * ((x.val * y.val : ℕ) : ℂ) / (N : ℂ)) := by
      have hcast : x * y = ((x.val * y.val : ℕ) : ZMod N) := by simp
      rw [hcast, omegaPow_natCast]
    rw [hxy, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  let emb : ZMod N → ZMod M := fun x ↦ (x.val : ZMod M)
  have hemb_inj : Function.Injective emb := by
    intro x y h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt x) (by omega)),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt y) (by omega))] at h1
    exact ZMod.val_injective N h1
  let w : ZMod M → ℂ := fun t ↦
    let s : ℤ := if t.val < N then (t.val : ℤ) else (t.val : ℤ) - (M : ℤ)
    Complex.exp (-Real.pi * Complex.I * (s : ℂ) ^ 2 / (N : ℂ))
  have hT_sub : T = (Matrix.circulant w).submatrix emb emb := by
    ext x y
    simp only [T, Matrix.submatrix_apply, Matrix.circulant_apply, Matrix.of_apply, w]
    have hdiff : (if (emb x - emb y).val < N then ((emb x - emb y).val : ℤ)
        else ((emb x - emb y).val : ℤ) - (M : ℤ)) = (x.val : ℤ) - (y.val : ℤ) := by
      have hx : x.val < N := ZMod.val_lt x
      have hy : y.val < N := ZMod.val_lt y
      by_cases hle : y.val ≤ x.val
      · have hval : (emb x - emb y).val = x.val - y.val := by
          have heq : emb x - emb y = ((x.val - y.val : ℕ) : ZMod M) := by
            simp [emb, Nat.cast_sub hle]
          rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [hval, ite_eq_left (by omega)]
        exact Nat.cast_sub hle
      · push Not at hle
        have hval : (emb x - emb y).val = M + x.val - y.val := by
          have hsub : M + x.val - y.val < M := by omega
          have heq : emb x - emb y = ((M + x.val - y.val : ℕ) : ZMod M) := by
            have hadd : (M + x.val - y.val) + y.val = M + x.val := by omega
            have hcast : ((M + x.val - y.val : ℕ) : ZMod M) + (y.val : ZMod M) =
                ((M + x.val : ℕ) : ZMod M) := by
              rw [← Nat.cast_add, hadd]
            have hM0 : ((M + x.val : ℕ) : ZMod M) = (x.val : ZMod M) := by
              simp [Nat.cast_add]
            rw [hM0] at hcast
            exact (eq_sub_of_add_eq hcast).symm
          rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hsub]
        have hnotlt : ¬ (M + x.val - y.val) < N := by omega
        rw [hval, ite_eq_right hnotlt]
        have : (y.val : ℤ) ≤ (M : ℤ) + (x.val : ℤ) := by omega
        omega
    rw [hdiff]
  calc rowColumnRigidity (dftMatrix N) (2 * r)
      = rowColumnRigidity (Matrix.diagonal diagVec * (T * Matrix.diagonal diagVec)) (2 * r) := by
        rw [hblue, Matrix.mul_assoc]
    _ ≤ rowColumnRigidity (T * Matrix.diagonal diagVec) (2 * r) :=
        rowColumnRigidity_mul_monomial_left (PaperLib.Matrix.isMonomialMatrix_diagonal diagVec) _ _
    _ ≤ rowColumnRigidity T (2 * r) :=
        rowColumnRigidity_mul_monomial_right T (PaperLib.Matrix.isMonomialMatrix_diagonal diagVec) _
    _ = rowColumnRigidity ((Matrix.circulant w).submatrix emb emb) (2 * r) := by rw [hT_sub]
    _ ≤ rowColumnRigidity (Matrix.circulant w) (2 * r) :=
        rowColumnRigidity_submatrix_le _ hemb_inj hemb_inj _
    _ ≤ (rowColumnRigidity (dftMatrix M) r) ^ 2 :=
        rowColumnRigidity_circulant_le_dftMatrix_sq M w r

end Bluestein

/-! ### 4. Good–Thomas CRT factorization of `dftMatrix` -/

section GoodThomasCRT

/-- Two-factor Good–Thomas CRT factorization: for coprime `a, b ≥ 1`, `dftMatrix (a * b)` is a
reindexing of `dftMatrix a ⊗ₖ dftMatrix b`. -/
theorem dftMatrix_mul_eq_reindex_kronecker {a b : ℕ} [NeZero a] [NeZero b]
    (hcop : Nat.Coprime a b) :
    ∃ (eRow eCol : ZMod (a * b) ≃ ZMod a × ZMod b),
      Matrix.reindex eRow eCol (dftMatrix (a * b)) = dftMatrix a ⊗ₖ dftMatrix b := by
  have : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  let crt : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  have hbu : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hcop.symm
  have hau : IsUnit (a : ZMod b) := (ZMod.isUnit_iff_coprime a b).mpr hcop
  let ub : (ZMod a)ˣ := hbu.unit
  let ua : (ZMod b)ˣ := hau.unit
  let eRow : ZMod (a * b) ≃ ZMod a × ZMod b :=
    crt.toEquiv.trans (Equiv.prodCongr (Units.mulLeft ub⁻¹) (Units.mulLeft ua⁻¹))
  let eCol : ZMod (a * b) ≃ ZMod a × ZMod b := crt.toEquiv
  refine ⟨eRow, eCol, ?_⟩
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    dftMatrix_apply]
  set x : ZMod (a * b) := eRow.symm (x₁, x₂)
  set y : ZMod (a * b) := eCol.symm (y₁, y₂)
  have hx_crt : crt x = (ub.val * x₁, ua.val * x₂) := by
    have h1 : eRow x = (x₁, x₂) := eRow.apply_symm_apply (x₁, x₂)
    dsimp only [eRow, Equiv.trans_apply, Equiv.prodCongr_apply, Units.mulLeft_apply] at h1
    have h1a : (ub⁻¹ : (ZMod a)ˣ).val * (crt x).1 = x₁ := (Prod.mk.inj h1).1
    have h1b : (ua⁻¹ : (ZMod b)ˣ).val * (crt x).2 = x₂ := (Prod.mk.inj h1).2
    refine Prod.ext ?_ ?_
    · rw [← h1a, ← mul_assoc, Units.mul_inv, one_mul]
    · rw [← h1b, ← mul_assoc, Units.mul_inv, one_mul]
  have hy_crt : crt y = (y₁, y₂) := eCol.apply_symm_apply (y₁, y₂)
  have hxy_crt : crt (x * y) = ((b : ZMod a) * (x₁ * y₁), (a : ZMod b) * (x₂ * y₂)) := by
    rw [map_mul, hx_crt, hy_crt]
    refine Prod.ext ?_ ?_
    · change (ub.val * x₁) * y₁ = (b : ZMod a) * (x₁ * y₁)
      have hub : ub.val = (b : ZMod a) := hbu.unit_spec
      rw [hub, mul_assoc]
    · change (ua.val * x₂) * y₂ = (a : ZMod b) * (x₂ * y₂)
      have hua : ua.val = (a : ZMod b) := hau.unit_spec
      rw [hua, mul_assoc]
  -- Now compare omegaPow (a * b) (x * y) with omegaPow a (x₁ * y₁) * omegaPow b (x₂ * y₂)
  let t : ℕ := b * (x₁ * y₁).val + a * (x₂ * y₂).val
  have ht_eq : (t : ZMod (a * b)) = x * y := by
    apply crt.injective
    rw [hxy_crt]
    have hcast : ∀ n : ℕ, crt (n : ZMod (a * b)) = ((n : ZMod a), (n : ZMod b)) := fun n ↦ by
      rw [map_natCast]; rfl
    rw [hcast t]
    refine Prod.ext ?_ ?_
    · simp [t]
    · simp [t]
  rw [← ht_eq, omegaPow_natCast]
  unfold omegaPow
  rw [← Complex.exp_add]
  congr 1
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  simp only [t, Nat.cast_add, Nat.cast_mul]
  field_simp [ha0, hb0]

private def zmodCastEquiv {a b : ℕ} (h : a = b) : ZMod a ≃ ZMod b :=
  Equiv.cast (congrArg ZMod h)

private lemma dftMatrix_reindex_cast {a b : ℕ} (h : a = b) :
    Matrix.reindex (zmodCastEquiv h) (zmodCastEquiv h) (dftMatrix a) = dftMatrix b := by
  subst h
  ext x y
  simp [zmodCastEquiv, Matrix.reindex_apply]

private def tupleIndexSuccEquivDFT {k : ℕ} (d : Fin (k + 1) → ℕ) :
    TupleIndex d ≃ Fin (d 0) × TupleIndex (fun j : Fin k ↦ d j.succ) where
  toFun x := (x 0, fun j ↦ x j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := Prod.ext (by simp) (by ext j; simp)

/-- `k`-factor Good–Thomas CRT matrix reindexing: for pairwise coprime moduli `q : Fin k → ℕ`
(all `≥ 1`), `dftMatrix (∏ i, q i)` reindexes to `piKronecker (fun i ↦ dftMatrixFin (q i))`. -/
theorem dftMatrix_prod_eq_reindex_piKronecker {k : ℕ} (q : Fin k → ℕ)
    [∀ i, NeZero (q i)] (hcop : Pairwise fun i j ↦ Nat.Coprime (q i) (q j))
    [NeZero (∏ i : Fin k, q i)] :
    ∃ (eRow eCol : ZMod (∏ i : Fin k, q i) ≃ TupleIndex q),
      Matrix.reindex eRow eCol (dftMatrix (∏ i : Fin k, q i)) =
        piKronecker fun i : Fin k ↦ dftMatrixFin (q i) := by
  induction k with
  | zero =>
    have h1 : (∏ i : Fin 0, q i) = 1 := Finset.prod_empty
    have hcard : Fintype.card (ZMod (∏ i : Fin 0, q i)) = Fintype.card (TupleIndex q) := by
      simp
    let e : ZMod (∏ i : Fin 0, q i) ≃ TupleIndex q := Fintype.equivOfCardEq hcard
    refine ⟨e, e, ?_⟩
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, dftMatrix_apply, piKronecker_apply,
      Finset.univ_eq_empty, Finset.prod_empty]
    have h0 : e.symm x * e.symm y = 0 := by
      have : Subsingleton (ZMod (∏ i : Fin 0, q i)) := by rw [h1]; infer_instance
      exact Subsingleton.elim _ _
    rw [h0, omegaPow_zero]
  | succ k ih =>
    let q' : Fin k → ℕ := fun j ↦ q j.succ
    have hcop' : Pairwise fun i j ↦ Nat.Coprime (q' i) (q' j) :=
      fun i j hij ↦ hcop ((Fin.succ_injective k).ne hij)
    have hcop0 : Nat.Coprime (q 0) (∏ j : Fin k, q' j) :=
      Nat.Coprime.prod_right fun j _ ↦ hcop (Fin.succ_ne_zero j).symm
    have hprod_ne : (∏ j : Fin k, q' j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ NeZero.ne (q' j)
    have : NeZero (∏ j : Fin k, q' j) := ⟨hprod_ne⟩
    have hprod_eq : (∏ i : Fin (k + 1), q i) = q 0 * (∏ j : Fin k, q' j) := Fin.prod_univ_succ q
    obtain ⟨eR0, eC0, hmul⟩ := dftMatrix_mul_eq_reindex_kronecker hcop0
    obtain ⟨eR', eC', hih⟩ := ih q' hcop'
    let eRow : ZMod (∏ i : Fin (k + 1), q i) ≃ TupleIndex q :=
      (((zmodCastEquiv hprod_eq).trans eR0).trans
        (Equiv.prodCongr (finEquivZMod (q 0)).symm eR')).trans (tupleIndexSuccEquivDFT q).symm
    let eCol : ZMod (∏ i : Fin (k + 1), q i) ≃ TupleIndex q :=
      (((zmodCastEquiv hprod_eq).trans eC0).trans
        (Equiv.prodCongr (finEquivZMod (q 0)).symm eC')).trans (tupleIndexSuccEquivDFT q).symm
    refine ⟨eRow, eCol, ?_⟩
    ext x y
    have hstep1 : (Matrix.reindex eRow eCol (dftMatrix (∏ i : Fin (k + 1), q i))) x y =
        (Matrix.reindex (Equiv.prodCongr (finEquivZMod (q 0)).symm eR')
          (Equiv.prodCongr (finEquivZMod (q 0)).symm eC')
          (dftMatrix (q 0) ⊗ₖ dftMatrix (∏ j : Fin k, q' j)))
          (tupleIndexSuccEquivDFT q x) (tupleIndexSuccEquivDFT q y) := by
      rw [← hmul, ← dftMatrix_reindex_cast hprod_eq]
      simp [eRow, eCol, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hstep1]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.symm_symm, Matrix.kroneckerMap_apply, piKronecker_apply,
      Fin.prod_univ_succ]
    change dftMatrix (q 0) (finEquivZMod (q 0) (x 0)) (finEquivZMod (q 0) (y 0)) *
        dftMatrix (∏ j : Fin k, q' j) (eR'.symm fun j ↦ x j.succ) (eC'.symm fun j ↦ y j.succ) = _
    congr 1
    · rw [dftMatrixFin_eq_reindex]
      simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    · have hih_xy := congrFun (congrFun hih (fun j : Fin k ↦ x j.succ)) (fun j : Fin k ↦ y j.succ)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, piKronecker_apply, q'] using hih_xy

/-- `k`-factor Good–Thomas CRT rigidity equality for pairwise coprime moduli `q : Fin k → ℕ`. -/
theorem rowColumnRigidity_dftMatrix_prod_eq_piKronecker {k : ℕ} (q : Fin k → ℕ)
    [∀ i, NeZero (q i)] (hcop : Pairwise fun i j ↦ Nat.Coprime (q i) (q j))
    [NeZero (∏ i : Fin k, q i)] (r : ℕ) :
    rowColumnRigidity (dftMatrix (∏ i : Fin k, q i)) r =
      rowColumnRigidity (piKronecker fun i : Fin k ↦ dftMatrixFin (q i)) r := by
  obtain ⟨eRow, eCol, h⟩ := dftMatrix_prod_eq_reindex_piKronecker q hcop
  rw [← h, rowColumnRigidity_reindex]

end GoodThomasCRT

/-! ### 5. One-step Cooley–Tukey factorization on iterated Kronecker products -/

section CooleyTukey

private def cooleyRowEquiv (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) :=
  finProdFinEquiv

private def cooleyColEquiv (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) :=
  (Equiv.prodComm (Fin a) (Fin b)).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm b a)))

private noncomputable def cooleyTwiddle (a b : ℕ) (p : Fin a × Fin b) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((p.2.val * p.1.val : ℕ) : ℂ) / ((a * b : ℕ) : ℂ))

private lemma dftMatrixFin_mul_eq_cooleyTukey (a b : ℕ) [NeZero a] [NeZero b] :
    Matrix.reindex (cooleyRowEquiv a b).symm (cooleyColEquiv a b).symm (dftMatrixFin (a * b)) =
      (dftMatrixFin a ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ)) *
        Matrix.diagonal (cooleyTwiddle a b) *
        ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ dftMatrixFin b) := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  simp only [Equiv.symm_symm, Matrix.mul_diagonal, Matrix.kroneckerMap_apply, Matrix.one_apply,
    cooleyRowEquiv, cooleyColEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    finCongr_apply, dftMatrixFin, Matrix.of_apply, Fin.val_cast]
  rw [Finset.sum_eq_single (y₁, x₂)]
  · simp only [ite_true, mul_one, one_mul, cooleyTwiddle]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)
    have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
    have hsplit :
        2 * ↑Real.pi * Complex.I * (((b * x₁.val + x₂.val) * (a * y₂.val + y₁.val) : ℕ) : ℂ) /
            ((a * b : ℕ) : ℂ) =
          (2 * ↑Real.pi * Complex.I * ((x₁.val * y₁.val : ℕ) : ℂ) / (a : ℂ) +
            2 * ↑Real.pi * Complex.I * ((x₂.val * y₁.val : ℕ) : ℂ) / ((a * b : ℕ) : ℂ) +
            2 * ↑Real.pi * Complex.I * ((x₂.val * y₂.val : ℕ) : ℂ) / (b : ℂ)) +
          ((x₁.val * y₂.val : ℕ) : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      field_simp [ha0, hb0]
      ring
    have hval1 : (finProdFinEquiv (x₁, x₂)).val = b * x₁.val + x₂.val := by
      simp [finProdFinEquiv]; ring
    have hval2 : (finProdFinEquiv (y₂, y₁)).val = a * y₂.val + y₁.val := by
      simp [finProdFinEquiv]; ring
    rw [show ((finProdFinEquiv (x₁, x₂)).val * (finProdFinEquiv (y₂, y₁)).val : ℕ) =
        (b * x₁.val + x₂.val) * (a * y₂.val + y₁.val) by rw [hval1, hval2]]
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rintro ⟨z₁, z₂⟩ _ hne
    by_cases hz2 : x₂ = z₂
    · have hz1 : z₁ ≠ y₁ := fun h ↦ hne (Prod.ext h hz2.symm)
      simp [hz1]
    · simp [hz2]
  · intro h; exact absurd (Finset.mem_univ _) h

private def tupleProdEquiv {m : ℕ} (a b : Fin m → ℕ) :
    (∀ j : Fin m, Fin (a j) × Fin (b j)) ≃ TupleIndex a × TupleIndex b where
  toFun f := (fun j ↦ (f j).1, fun j ↦ (f j).2)
  invFun p := fun j ↦ (p.1 j, p.2 j)
  left_inv f := funext fun j ↦ Prod.eta (f j)
  right_inv _p := Prod.ext rfl rfl

/-- **One-step Cooley–Tukey rigidity bound on iterated Kronecker products**:
for any `a, b : Fin m → ℕ` (all `≥ 1`),
$$R_{\mathbb{C}}^{rc}\!\left(\bigotimes_{j} F_{a_j b_j},\; r_A \prod_j b_j + r_B \prod_j a_j\right)
\le R_{\mathbb{C}}^{rc}\!\left(\bigotimes_j F_{a_j},\; r_A\right) \cdot
  R_{\mathbb{C}}^{rc}\!\left(\bigotimes_j F_{b_j},\; r_B\right).$$ -/
theorem rowColumnRigidity_piKronecker_dftMatrixFin_mul_le {m : ℕ} (a b : Fin m → ℕ)
    [∀ j, NeZero (a j)] [∀ j, NeZero (b j)] (rA rB : ℕ) :
    rowColumnRigidity (piKronecker fun j : Fin m ↦ dftMatrixFin (a j * b j))
      (rA * (∏ j : Fin m, b j) + rB * (∏ j : Fin m, a j)) ≤
      rowColumnRigidity (piKronecker fun j : Fin m ↦ dftMatrixFin (a j)) rA *
        rowColumnRigidity (piKronecker fun j : Fin m ↦ dftMatrixFin (b j)) rB := by
  let eRow : TupleIndex (fun j ↦ a j * b j) ≃ TupleIndex a × TupleIndex b :=
    (Equiv.piCongrRight fun j ↦ (cooleyRowEquiv (a j) (b j)).symm).trans (tupleProdEquiv a b)
  let eCol : TupleIndex (fun j ↦ a j * b j) ≃ TupleIndex a × TupleIndex b :=
    (Equiv.piCongrRight fun j ↦ (cooleyColEquiv (a j) (b j)).symm).trans (tupleProdEquiv a b)
  let FA : Matrix (TupleIndex a) (TupleIndex a) ℂ := piKronecker fun j ↦ dftMatrixFin (a j)
  let FB : Matrix (TupleIndex b) (TupleIndex b) ℂ := piKronecker fun j ↦ dftMatrixFin (b j)
  let D : Matrix (TupleIndex a × TupleIndex b) (TupleIndex a × TupleIndex b) ℂ :=
    Matrix.diagonal fun p ↦ ∏ j : Fin m, cooleyTwiddle (a j) (b j) (p.1 j, p.2 j)
  have hfac : Matrix.reindex eRow eCol (piKronecker fun j : Fin m ↦ dftMatrixFin (a j * b j)) =
      (FA ⊗ₖ (1 : Matrix (TupleIndex b) (TupleIndex b) ℂ)) * D *
        ((1 : Matrix (TupleIndex a) (TupleIndex a) ℂ) ⊗ₖ FB) := by
    ext ⟨xA, xB⟩ ⟨yA, yB⟩
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    simp only [piKronecker_apply, Matrix.mul_diagonal, Matrix.kroneckerMap_apply, Matrix.one_apply,
      D, FA, FB]
    rw [Finset.sum_eq_single (yA, xB)]
    · simp only [ite_true, mul_one, one_mul, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hct := congrFun (congrFun (dftMatrixFin_mul_eq_cooleyTukey (a j) (b j)) (xA j, xB j))
        (yA j, yB j)
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply] at hct
      simp only [Equiv.symm_symm, Matrix.mul_diagonal, Matrix.kroneckerMap_apply,
        Matrix.one_apply] at hct
      rw [Finset.sum_eq_single (yA j, xB j)] at hct
      · simp only [ite_true, mul_one, one_mul] at hct
        simpa [eRow, eCol, tupleProdEquiv] using hct
      · rintro ⟨z₁, z₂⟩ _ hne
        by_cases hz2 : xB j = z₂
        · have hz1 : z₁ ≠ yA j := fun h ↦ hne (Prod.ext h hz2.symm)
          simp [hz1]
        · simp [hz2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨zA, zB⟩ _ hne
      by_cases hzB : xB = zB
      · have hzA : zA ≠ yA := fun h ↦ hne (Prod.ext h hzB.symm)
        simp [hzA]
      · simp [hzB]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← rowColumnRigidity_reindex eRow eCol, hfac, Matrix.mul_assoc]
  refine (rowColumnRigidity_mul_le _ _ (rA * ∏ j : Fin m, b j) (rB * ∏ j : Fin m, a j)).trans ?_
  have h1 : rowColumnRigidity (FA ⊗ₖ (1 : Matrix (TupleIndex b) (TupleIndex b) ℂ))
      (rA * ∏ j : Fin m, b j) ≤ rowColumnRigidity FA rA := by
    have hcardB : Fintype.card (TupleIndex b) = ∏ j : Fin m, b j := by
      simp only [Fintype.card_pi, Fintype.card_fin]
    have h := rowColumnRigidity_kronecker_le FA (1 : Matrix (TupleIndex b) (TupleIndex b) ℂ) rA 0
    rw [hcardB, zero_mul, add_zero] at h
    have h1_le : rowColumnRigidity (1 : Matrix (TupleIndex b) (TupleIndex b) ℂ) 0 ≤ 1 :=
      rowColumnRigidity_zero_le_one_of_isMonomialMatrix isMonomialMatrix_one
    exact h.trans (by simpa using Nat.mul_le_mul_left (rowColumnRigidity FA rA) h1_le)
  have h2 : rowColumnRigidity (D * ((1 : Matrix (TupleIndex a) (TupleIndex a) ℂ) ⊗ₖ FB))
      (rB * ∏ j : Fin m, a j) ≤ rowColumnRigidity FB rB := by
    refine (rowColumnRigidity_mul_monomial_left
      (PaperLib.Matrix.isMonomialMatrix_diagonal _) _ _).trans ?_
    have hcardA : Fintype.card (TupleIndex a) = ∏ j : Fin m, a j := by
      simp only [Fintype.card_pi, Fintype.card_fin]
    have h := rowColumnRigidity_kronecker_le (1 : Matrix (TupleIndex a) (TupleIndex a) ℂ) FB 0 rB
    rw [hcardA, zero_mul, zero_add] at h
    have h1_le : rowColumnRigidity (1 : Matrix (TupleIndex a) (TupleIndex a) ℂ) 0 ≤ 1 :=
      rowColumnRigidity_zero_le_one_of_isMonomialMatrix isMonomialMatrix_one
    exact h.trans (by simpa using Nat.mul_le_mul_right (rowColumnRigidity FB rB) h1_le)
  exact Nat.mul_le_mul h1 h2

end CooleyTukey

/-! ### 6. Rader's prime-order decomposition `F_q = R_q + zeroPad(C_{q - 1})` -/

section Rader

/-- Rank-`≤ 2` border matrix of `dftMatrixFin q`: `1` on row `0` and column `0`, `0` elsewhere. -/
def raderBorder (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦ if i.val = 0 ∨ j.val = 0 then 1 else 0

theorem rank_raderBorder_le_two (q : ℕ) : (raderBorder q).rank ≤ 2 := by
  let U : Matrix (Fin q) (Fin 2) ℂ := Matrix.of fun i t ↦
    if t = 0 then (if i.val = 0 then 1 else 0) else (if i.val = 0 then 0 else 1)
  let V : Matrix (Fin 2) (Fin q) ℂ := Matrix.of fun t j ↦
    if t = 0 then 1 else (if j.val = 0 then 1 else 0)
  have hfac : raderBorder q = U * V := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [raderBorder, U, V, Matrix.of_apply, Fin.isValue, ite_true, one_ne_zero, ite_false]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj]
  rw [hfac]
  exact (U.rank_mul_le_left V).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin 2))

/-- **Rader's decomposition**: for every prime `q`, there exist embeddings
`fRow, fCol : Fin (q - 1) ↪ Fin q` and a vector `w : ZMod (q - 1) → ℂ` such that
`dftMatrixFin q = raderBorder q + zeroPadMatrix fRow fCol (circulantFin w)`. -/
theorem exists_rader_decomp {q : ℕ} (hq : q.Prime) :
    have : NeZero (q - 1) := ⟨by have := hq.two_le; omega⟩
    ∃ (fRow fCol : Fin (q - 1) ↪ Fin q) (w : ZMod (q - 1) → ℂ),
      dftMatrixFin q = raderBorder q + zeroPadMatrix fRow fCol (circulantFin w) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : 2 ≤ q := hq.two_le
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (q - 1) := ⟨by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hcard_u : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  have hord_inv : orderOf g⁻¹ = q - 1 := by rw [orderOf_inv, hord]
  let fRowFun : Fin (q - 1) → Fin q := fun u ↦ (finEquivZMod q).symm ((g ^ u.val : (ZMod q)ˣ).val)
  let fColFun : Fin (q - 1) → Fin q := fun v ↦ (finEquivZMod q).symm ((g⁻¹ ^ v.val : (ZMod q)ˣ).val)
  have hfRow_inj : Function.Injective fRowFun := by
    intro u₁ u₂ h
    have h1 : (g ^ u₁.val : (ZMod q)ˣ) = g ^ u₂.val :=
      Units.ext ((finEquivZMod q).symm.injective h)
    have hmod : u₁.val ≡ u₂.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp h1
    rw [hord, Nat.ModEq, Nat.mod_eq_of_lt u₁.isLt, Nat.mod_eq_of_lt u₂.isLt] at hmod
    exact Fin.ext hmod
  have hfCol_inj : Function.Injective fColFun := by
    intro v₁ v₂ h
    have h1 : (g⁻¹ ^ v₁.val : (ZMod q)ˣ) = g⁻¹ ^ v₂.val :=
      Units.ext ((finEquivZMod q).symm.injective h)
    have hmod : v₁.val ≡ v₂.val [MOD orderOf g⁻¹] := pow_eq_pow_iff_modEq.mp h1
    rw [hord_inv, Nat.ModEq, Nat.mod_eq_of_lt v₁.isLt, Nat.mod_eq_of_lt v₂.isLt] at hmod
    exact Fin.ext hmod
  let fRow : Fin (q - 1) ↪ Fin q := ⟨fRowFun, hfRow_inj⟩
  let fCol : Fin (q - 1) ↪ Fin q := ⟨fColFun, hfCol_inj⟩
  let w : ZMod (q - 1) → ℂ := fun t ↦ omegaPow q ((g ^ t.val : (ZMod q)ˣ).val)
  have hfRow_ne0 : ∀ u : Fin (q - 1), (fRow u).val ≠ 0 := by
    intro u h0
    have hval0 : ((g ^ u.val : (ZMod q)ˣ).val).val = 0 := h0
    exact Units.ne_zero (g ^ u.val) ((ZMod.val_eq_zero _).mp hval0)
  have hfCol_ne0 : ∀ v : Fin (q - 1), (fCol v).val ≠ 0 := by
    intro v h0
    have hval0 : ((g⁻¹ ^ v.val : (ZMod q)ˣ).val).val = 0 := h0
    exact Units.ne_zero (g⁻¹ ^ v.val) ((ZMod.val_eq_zero _).mp hval0)
  have hfRow_surj : ∀ i : Fin q, i.val ≠ 0 → ∃ u : Fin (q - 1), fRow u = i := by
    intro i hi0
    have hz : finEquivZMod q i ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      simp only [finEquivZMod, Equiv.coe_fn_mk, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt,
        ZMod.val_zero] at hv
      exact hi0 hv
    let ui : (ZMod q)ˣ := Units.mk0 (finEquivZMod q i) hz
    obtain ⟨k, hk⟩ := hg ui
    set r := (k % ((q - 1 : ℕ) : ℤ)).toNat
    have hr_lt : r < q - 1 := by
      have hpos : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by omega
      have h1 := Int.emod_lt_of_pos k hpos
      have h2 := Int.emod_nonneg k hpos.ne'
      omega
    have hgr : g ^ r = ui := by
      have hr_int : (r : ℤ) = k % ((q - 1 : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
      rw [← zpow_natCast, hr_int, ← hk]
      have hmod : k % ((q - 1 : ℕ) : ℤ) ≡ k [ZMOD (orderOf g : ℤ)] := by
        rw [hord]; exact Int.mod_modEq k ((q - 1 : ℕ) : ℤ)
      exact zpow_eq_zpow_iff_modEq.mpr hmod
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    change (finEquivZMod q).symm ((g ^ r : (ZMod q)ˣ).val) = i
    rw [hgr]
    exact (finEquivZMod q).symm_apply_apply i
  have hfCol_surj : ∀ j : Fin q, j.val ≠ 0 → ∃ v : Fin (q - 1), fCol v = j := by
    intro j hj0
    have hz : finEquivZMod q j ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      simp only [finEquivZMod, Equiv.coe_fn_mk, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt,
        ZMod.val_zero] at hv
      exact hj0 hv
    let uj : (ZMod q)ˣ := Units.mk0 (finEquivZMod q j) hz
    obtain ⟨k, hk⟩ := hg uj⁻¹
    set r := (k % ((q - 1 : ℕ) : ℤ)).toNat
    have hr_lt : r < q - 1 := by
      have hpos : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by omega
      have h1 := Int.emod_lt_of_pos k hpos
      have h2 := Int.emod_nonneg k hpos.ne'
      omega
    have hgr : g⁻¹ ^ r = uj := by
      have hr_int : (r : ℤ) = k % ((q - 1 : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
      have h1 : g ^ r = uj⁻¹ := by
        rw [← zpow_natCast, hr_int, ← hk]
        have hmod : k % ((q - 1 : ℕ) : ℤ) ≡ k [ZMOD (orderOf g : ℤ)] := by
          rw [hord]; exact Int.mod_modEq k ((q - 1 : ℕ) : ℤ)
        exact zpow_eq_zpow_iff_modEq.mpr hmod
      rw [inv_pow, h1, inv_inv]
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    change (finEquivZMod q).symm ((g⁻¹ ^ r : (ZMod q)ˣ).val) = j
    rw [hgr]
    exact (finEquivZMod q).symm_apply_apply j
  refine ⟨fRow, fCol, w, ?_⟩
  ext i j
  simp only [Matrix.add_apply]
  by_cases hij : i.val = 0 ∨ j.val = 0
  · have hborder : raderBorder q i j = 1 := by
      unfold raderBorder; simp only [Matrix.of_apply, hij, ite_true]
    have hdft : dftMatrixFin q i j = 1 := by
      rcases hij with hi | hj
      · simp [dftMatrixFin, hi]
      · simp [dftMatrixFin, hj]
    have hpad : zeroPadMatrix fRow fCol (circulantFin w) i j = 0 := by
      rcases hij with hi | hj
      · refine zeroPadMatrix_apply_of_not_mem_left fRow fCol _ ?_ j
        rintro ⟨u, rfl⟩; exact hfRow_ne0 u hi
      · refine zeroPadMatrix_apply_of_not_mem_right fRow fCol _ i ?_
        rintro ⟨v, rfl⟩; exact hfCol_ne0 v hj
    rw [hdft, hborder, hpad, add_zero]
  · push Not at hij
    obtain ⟨u, rfl⟩ := hfRow_surj i hij.1
    obtain ⟨v, rfl⟩ := hfCol_surj j hij.2
    have hnot : ¬ ((fRow u).val = 0 ∨ (fCol v).val = 0) :=
      not_or.mpr ⟨hfRow_ne0 u, hfCol_ne0 v⟩
    have hborder : raderBorder q (fRow u) (fCol v) = 0 := by
      unfold raderBorder; simp only [Matrix.of_apply, hnot, ite_false]
    rw [hborder, zero_add, zeroPadMatrix_apply_emb]
    simp only [circulantFin, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.circulant_apply, dftMatrixFin_eq_reindex, dftMatrix_apply, w]
    have hf1 : finEquivZMod q (fRow u) = (g ^ u.val : (ZMod q)ˣ).val :=
      (finEquivZMod q).apply_symm_apply _
    have hf2 : finEquivZMod q (fCol v) = (g⁻¹ ^ v.val : (ZMod q)ˣ).val :=
      (finEquivZMod q).apply_symm_apply _
    rw [hf1, hf2]
    congr 1
    have hpow_eq : (g ^ u.val) * (g⁻¹ ^ v.val) =
        g ^ (finEquivZMod (q - 1) u - finEquivZMod (q - 1) v).val := by
      have hmod : (finEquivZMod (q - 1) u - finEquivZMod (q - 1) v).val +
        v.val ≡ u.val [MOD orderOf g] := by
        rw [hord, ← ZMod.natCast_eq_natCast_iff]
        simp [finEquivZMod]
      have hmul : g ^ (finEquivZMod (q - 1) u - finEquivZMod (q - 1) v).val * g ^ v.val =
        g ^ u.val := by
        rw [← pow_add]
        exact pow_eq_pow_iff_modEq.mpr hmod
      calc (g ^ u.val) * (g⁻¹ ^ v.val)
          = (g ^ (finEquivZMod (q - 1) u - finEquivZMod (q -
            1) v).val * g ^ v.val) * (g⁻¹ ^ v.val) := by
            rw [hmul]
        _ = g ^ (finEquivZMod (q - 1) u - finEquivZMod (q -
          1) v).val * (g ^ v.val * (g ^ v.val)⁻¹) := by
            rw [inv_pow, mul_assoc]
        _ = g ^ (finEquivZMod (q - 1) u - finEquivZMod (q - 1) v).val := by simp
    exact congrArg Units.val hpow_eq

end Rader

end Papers.arxiv_2103_05631
