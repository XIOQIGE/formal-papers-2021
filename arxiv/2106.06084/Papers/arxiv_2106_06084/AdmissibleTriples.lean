module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Schmidt, "A determinant of the
   Artin-Hasse exponential coefficients", arXiv:2106.06084, https://arxiv.org/abs/2106.06084.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06084.StaircaseTableaux

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Admissible Triples, Sharp Repairs, and Universal Prime Counterexamples

This module formalizes the enumeration of `n`-admissible triples `(S, T, u)` from Section 2
(Lemma 2.5) of Matthew Schmidt, *A determinant of the Artin-Hasse
exponential coefficients*, `arXiv:2106.06084v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_06084.admissibleTripleSigmaEquiv`,
  `Papers.arxiv_2106_06084.instFintypeAdmissibleTriple`: fiberwise sigma decomposition and
  finiteness of `AdmissibleTriple p n`.
- `Papers.arxiv_2106_06084.sum_admissibleUpperBound_eq`,
  `Papers.arxiv_2106_06084.card_admissibleTriple_eq_sum_toNat`,
  `Papers.arxiv_2106_06084.sq_mul_le_card_admissibleTriple`,
  `Papers.arxiv_2106_06084.card_admissibleTriple_eq_iff`: exact signed-sum cancellation,
  truncated-upper-bound formula, lower bound `|T_{n-1}|^2 * p ≤ |AdmissibleTriple p n|`, and
  equality criterion.
- `Papers.arxiv_2106_06084.card_admissibleTriple_eq_of_le_two`,
  `Papers.arxiv_2106_06084.card_admissibleTriple_two_three`: sharp repairs for `n ≤ 2` and for
  `(p, n) = (2, 3)`.
- `Papers.arxiv_2106_06084.counterexampleS32`,
  `Papers.arxiv_2106_06084.counterexampleT32`,
  `Papers.arxiv_2106_06084.card_admissibleTriple_three_three`,
  `Papers.arxiv_2106_06084.card_admissibleTriple_three_three_ne`,
  `Papers.arxiv_2106_06084.counterexampleS23`,
  `Papers.arxiv_2106_06084.counterexampleT23`,
  `Papers.arxiv_2106_06084.card_admissibleTriple_two_four_ne`,
  `Papers.arxiv_2106_06084.exists_prime_card_admissibleTriple_ne`: concrete counterexamples at
  `(p, n) = (3, 3)` (`2196 ≠ 2187`) and `(p, n) = (2, 4)`.
- `Papers.arxiv_2106_06084.counterexampleS3OfGeTwo`,
  `Papers.arxiv_2106_06084.counterexampleT3OfGeTwo`,
  `Papers.arxiv_2106_06084.admissibleUpperBound_counterexample3OfGeTwo`,
  `Papers.arxiv_2106_06084.forall_ge_two_card_admissibleTriple_four_ne`,
  `Papers.arxiv_2106_06084.forall_prime_exists_card_admissibleTriple_ne`: universal prime
  refutation showing `|AdmissibleTriple p 4| ≠ |T_3|^2 * p` for every integer `p ≥ 2` (and hence
  every prime `p`).
-/

public section

namespace Papers.arxiv_2106_06084

open scoped Papers.arxiv_2106_06084

/-! ### 1. Fiberwise decomposition and finiteness of `AdmissibleTriple p n` -/

/-- Fiberwise decomposition of `AdmissibleTriple p n` over `(S, T)` and bounded `u`. -/
def admissibleTripleSigmaEquiv (p n : ℕ) :
    AdmissibleTriple p n ≃
      Σ ST : StaircaseTableau p (n - 1) × StaircaseTableau p (n - 1),
        Finset.Icc (1 : ℤ) (admissibleUpperBound p (n - 1) ST.1 ST.2) where
  toFun x :=
    ⟨(x.1.1, x.1.2.1),
      ⟨x.1.2.2, Finset.mem_Icc.mpr ((isAdmissibleTriple_iff p n x.1.1 x.1.2.1 x.1.2.2).mp x.2)⟩⟩
  invFun y :=
    ⟨(y.1.1, y.1.2, y.2.1),
      (isAdmissibleTriple_iff p n y.1.1 y.1.2 y.2.1).mpr (Finset.mem_Icc.mp y.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem admissibleTripleSigmaEquiv_apply (p n : ℕ) (x : AdmissibleTriple p n) :
    admissibleTripleSigmaEquiv p n x =
      ⟨(x.1.1, x.1.2.1),
        ⟨x.1.2.2,
          Finset.mem_Icc.mpr ((isAdmissibleTriple_iff p n x.1.1 x.1.2.1 x.1.2.2).mp x.2)⟩⟩ := by
  rw [admissibleTripleSigmaEquiv]; rfl

@[simp]
theorem admissibleTripleSigmaEquiv_symm_apply (p n : ℕ)
    (y : Σ ST : StaircaseTableau p (n - 1) × StaircaseTableau p (n - 1),
      Finset.Icc (1 : ℤ) (admissibleUpperBound p (n - 1) ST.1 ST.2)) :
    (admissibleTripleSigmaEquiv p n).symm y =
      ⟨(y.1.1, y.1.2, y.2.1),
        (isAdmissibleTriple_iff p n y.1.1 y.1.2 y.2.1).mpr (Finset.mem_Icc.mp y.2.2)⟩ := by
  rw [admissibleTripleSigmaEquiv]; rfl

instance instFintypeAdmissibleTriple (p n : ℕ) : Fintype (AdmissibleTriple p n) :=
  Fintype.ofEquiv _ (admissibleTripleSigmaEquiv p n).symm

/-! ### 2. Signed-weight cancellation and admissible-triple cardinality -/

/-- Exact signed-weight sum over `T_{n-1} × T_{n-1}`: the antisymmetric first-column difference
cancels by symmetry, leaving `|T_{n-1}|^2 * p`. -/
theorem sum_admissibleUpperBound_eq (p n : ℕ) :
    ∑ S : StaircaseTableau p (n - 1),
        ∑ T : StaircaseTableau p (n - 1), admissibleUpperBound p (n - 1) S T =
      (Fintype.card (StaircaseTableau p (n - 1)) : ℤ) ^ 2 * (p : ℤ) := by
  let f : StaircaseTableau p (n - 1) → ℤ := fun X ↦ ∑ k ∈ Finset.range (n - 1), X.1 k 0
  have hrewrite : ∀ S T : StaircaseTableau p (n - 1),
      admissibleUpperBound p (n - 1) S T = (p : ℤ) + (f T - f S) := fun S T ↦ by
    simp [admissibleUpperBound_def, f, Finset.sum_sub_distrib]
  simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcancel :
      (∑ S : StaircaseTableau p (n - 1), ∑ T : StaircaseTableau p (n - 1), (f T - f S)) = 0 := by
    have hswap :
        (∑ S : StaircaseTableau p (n - 1), ∑ T : StaircaseTableau p (n - 1), (f T - f S)) =
          ∑ S : StaircaseTableau p (n - 1), ∑ T : StaircaseTableau p (n - 1), (f S - f T) :=
      Finset.sum_comm
    have hneg :
        (∑ S : StaircaseTableau p (n - 1), ∑ T : StaircaseTableau p (n - 1), (f S - f T)) =
          -(∑ S : StaircaseTableau p (n - 1), ∑ T : StaircaseTableau p (n - 1), (f T - f S)) := by
      simp_rw [← Finset.sum_neg_distrib, neg_sub]
    linarith
  rw [hcancel]; ring

/-- Exact cardinality of `AdmissibleTriple p n`: each pair `(S, T)` contributes
`(admissibleUpperBound p (n - 1) S T).toNat` choices for `u`. -/
theorem card_admissibleTriple_eq_sum_toNat (p n : ℕ) :
    Fintype.card (AdmissibleTriple p n) =
      ∑ S : StaircaseTableau p (n - 1),
        ∑ T : StaircaseTableau p (n - 1), (admissibleUpperBound p (n - 1) S T).toNat := by
  rw [Fintype.card_congr (admissibleTripleSigmaEquiv p n), Fintype.card_sigma,
    ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  dsimp only; rw [Fintype.card_coe, Int.card_Icc]; omega

/-- The total number of `n`-admissible triples is always at least `|T_{n-1}|^2 * p`. -/
theorem sq_mul_le_card_admissibleTriple (p n : ℕ) :
    Fintype.card (StaircaseTableau p (n - 1)) ^ 2 * p ≤ Fintype.card (AdmissibleTriple p n) := by
  rw [← Nat.cast_le (α := ℤ), card_admissibleTriple_eq_sum_toNat]
  push_cast
  rw [← sum_admissibleUpperBound_eq p n]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Int.self_le_toNat _

/-- Equality `|AdmissibleTriple p n| = |T_{n-1}|^2 * p` holds iff every pair `(S, T)` has
`0 ≤ admissibleUpperBound p (n - 1) S T`. -/
theorem card_admissibleTriple_eq_iff (p n : ℕ) :
    Fintype.card (AdmissibleTriple p n) = Fintype.card (StaircaseTableau p (n - 1)) ^ 2 * p ↔
      ∀ S T : StaircaseTableau p (n - 1), 0 ≤ admissibleUpperBound p (n - 1) S T := by
  rw [← Nat.cast_inj (R := ℤ), card_admissibleTriple_eq_sum_toNat]
  push_cast
  rw [← sum_admissibleUpperBound_eq p n, eq_comm]
  constructor
  · intro hEq S T
    by_contra hlt
    have hstrict :
        admissibleUpperBound p (n - 1) S T < ((admissibleUpperBound p (n - 1) S T).toNat : ℤ) := by
      omega
    have hinner :
        ∑ T' : StaircaseTableau p (n - 1), admissibleUpperBound p (n - 1) S T' <
          ∑ T' : StaircaseTableau p (n - 1),
            ((admissibleUpperBound p (n - 1) S T').toNat : ℤ) :=
      Finset.sum_lt_sum (fun _ _ ↦ Int.self_le_toNat _) ⟨T, Finset.mem_univ T, hstrict⟩
    have houter :
        (∑ S' : StaircaseTableau p (n - 1),
            ∑ T' : StaircaseTableau p (n - 1), admissibleUpperBound p (n - 1) S' T') <
          ∑ S' : StaircaseTableau p (n - 1),
            ∑ T' : StaircaseTableau p (n - 1),
              ((admissibleUpperBound p (n - 1) S' T').toNat : ℤ) :=
      Finset.sum_lt_sum (fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Int.self_le_toNat _)
        ⟨S, Finset.mem_univ S, hinner⟩
    exact houter.ne hEq
  · intro hnonneg
    exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦
      (Int.toNat_of_nonneg (hnonneg S T)).symm

/-! ### 3. Sharp repairs for `n ≤ 2` and `(p, n) = (2, 3)` -/

/-- Repaired admissible-triple count for `n ≤ 2`: `|AdmissibleTriple p n| = |T_{n-1}|^2 * p`. -/
theorem card_admissibleTriple_eq_of_le_two (p : ℕ) {n : ℕ} (hn : n ≤ 2) :
    Fintype.card (AdmissibleTriple p n) = Fintype.card (StaircaseTableau p (n - 1)) ^ 2 * p := by
  rcases n with _ | _ | _ | n
  · rw [card_admissibleTriple_eq_iff]; intro _ _; simp [admissibleUpperBound_def]
  · rw [card_admissibleTriple_eq_iff]; intro _ _; simp [admissibleUpperBound_def]
  · rw [card_admissibleTriple_eq_iff]; intro S T
    simp only [admissibleUpperBound_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    have hS : S.1 0 0 ≤ (p : ℤ) := by
      simpa using ((isStaircaseTableau_def p 1 S.1).mp S.2 (by simp : (0,
        0) ∈ YoungDiagram.staircase 1)).2
    have hT : 1 ≤ T.1 0 0 :=
      ((isStaircaseTableau_def p 1 T.1).mp T.2 (by simp : (0, 0) ∈ YoungDiagram.staircase 1)).1
    linarith
  · omega

/-- Repaired admissible-triple count at `p = 2, n = 3`: `|AdmissibleTriple 2 3| = |T_2|^2 * 2`. -/
theorem card_admissibleTriple_two_three :
    Fintype.card (AdmissibleTriple 2 3) = Fintype.card (StaircaseTableau 2 2) ^ 2 * 2 := by
  rw [card_admissibleTriple_eq_iff]; intro S T
  have hScol : ∑ k ∈ Finset.range 2, S.1 k 0 ≤ ((2 : ℕ) : ℤ) * 2 :=
    S.2.sum_range_col_le (by simp : (1, 0) ∈ YoungDiagram.staircase 2)
  have hT0 : 1 ≤ T.1 0 0 :=
    ((isStaircaseTableau_def 2 2 T.1).mp T.2 (by simp : (0, 0) ∈ YoungDiagram.staircase 2)).1
  have hT1 : 1 ≤ T.1 1 0 :=
    ((isStaircaseTableau_def 2 2 T.1).mp T.2 (by simp : (1, 0) ∈ YoungDiagram.staircase 2)).1
  simp only [admissibleUpperBound_def, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add] at hScol ⊢
  norm_num at hScol ⊢; linarith

/-! ### 4. Concrete counterexamples at `(p, n) = (3, 3)` and `(p, n) = (2, 4)` -/

private abbrev StaircaseTwoParam (p : ℕ) : Type :=
  Σ ab : Finset.Icc (1 : ℤ) (p : ℤ) × Finset.Icc (1 : ℤ) (p : ℤ),
    Finset.Icc (1 : ℤ) ((p : ℤ) + ab.2.1 - ab.1.1)

private def staircaseTwoTableau (p : ℕ) (x : StaircaseTwoParam p) :
    IntTableau (YoungDiagram.staircase 2) :=
  staircaseOfFn 2 fun i j ↦
    match i, j with | 0, 0 => x.1.1.1 | 0, 1 => x.1.2.1 | 1, 0 => x.2.1 | _, _ => 0

private lemma isStaircaseTableau_two_of_fn {p : ℕ} (f : ℕ → ℕ → ℤ)
    (h00 : 1 ≤ f 0 0 ∧ f 0 0 ≤ p) (h01 : 1 ≤ f 0 1 ∧ f 0 1 ≤ p)
    (h10 : 1 ≤ f 1 0 ∧ f 1 0 ≤ (p : ℤ) + (f 0 1 - f 0 0)) :
    IsStaircaseTableau p 2 (staircaseOfFn 2 f) := by
  rw [isStaircaseTableau_def]
  intro i j hij
  rw [mem_staircase] at hij
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    simp only [staircaseOfFn_apply, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, add_zero] <;> omega

private lemma isStaircaseTableau_three_of_fn {p : ℕ} (f : ℕ → ℕ → ℤ)
    (h00 : 1 ≤ f 0 0 ∧ f 0 0 ≤ p) (h01 : 1 ≤ f 0 1 ∧ f 0 1 ≤ p)
    (h02 : 1 ≤ f 0 2 ∧ f 0 2 ≤ p)
    (h10 : 1 ≤ f 1 0 ∧ f 1 0 ≤ (p : ℤ) + (f 0 1 - f 0 0))
    (h11 : 1 ≤ f 1 1 ∧ f 1 1 ≤ (p : ℤ) + (f 0 2 - f 0 1))
    (h20 : 1 ≤ f 2 0 ∧ f 2 0 ≤ (p : ℤ) + ((f 0 1 - f 0 0) + (f 1 1 - f 1 0))) :
    IsStaircaseTableau p 3 (staircaseOfFn 3 f) := by
  rw [isStaircaseTableau_def]
  intro i j hij
  rw [mem_staircase] at hij
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
    simp only [staircaseOfFn_apply, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, add_zero, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte] <;> omega

private def staircaseTableauTwoEquiv (p : ℕ) : StaircaseTableau p 2 ≃ StaircaseTwoParam p where
  toFun T :=
    ⟨(⟨T.1 0 0, Finset.mem_Icc.mpr <| by
          simpa using (isStaircaseTableau_def p 2 T.1).mp T.2
            (by simp : (0, 0) ∈ YoungDiagram.staircase 2)⟩,
      ⟨T.1 0 1, Finset.mem_Icc.mpr <| by
          simpa using (isStaircaseTableau_def p 2 T.1).mp T.2
            (by simp : (0, 1) ∈ YoungDiagram.staircase 2)⟩),
      ⟨T.1 1 0, Finset.mem_Icc.mpr <| by
        simpa [add_sub_assoc] using (isStaircaseTableau_def p 2 T.1).mp T.2
          (by simp : (1, 0) ∈ YoungDiagram.staircase 2)⟩⟩
  invFun x :=
    ⟨staircaseTwoTableau p x, by
      have ha := Finset.mem_Icc.mp x.1.1.2
      have hb := Finset.mem_Icc.mp x.1.2.2
      have hc := Finset.mem_Icc.mp x.2.2
      exact isStaircaseTableau_two_of_fn _ ha hb
        (by simp only; omega)⟩
  left_inv T := by
    refine Subtype.ext (IntTableau.ext_on_mem fun i j hij ↦ ?_)
    rw [mem_staircase] at hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | omega | simp [staircaseTwoTableau]
  right_inv x := by
    ext : 1
    · ext <;> simp [staircaseTwoTableau]
    · simp [staircaseTwoTableau]

/-- Concrete staircase tableau `S ∈ T_2` at `p = 3` with rows `[1, 3]` and `[5]`. -/
def counterexampleS32 : StaircaseTableau 3 2 :=
  ⟨staircaseOfFn 2 fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => 3 | 1, 0 => 5 | _, _ => 0,
    isStaircaseTableau_two_of_fn _ (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete staircase tableau `T ∈ T_2` at `p = 3` with all active entries equal to `1`. -/
def counterexampleT32 : StaircaseTableau 3 2 :=
  ⟨staircaseOfFn 2 fun _ _ ↦ 1,
    isStaircaseTableau_two_of_fn _ (by norm_num) (by norm_num) (by norm_num)⟩

/-- At `p = 3, n = 3`, `admissibleUpperBound` on `(counterexampleS32, counterexampleT32)` is
`-1`. -/
theorem admissibleUpperBound_counterexample32 :
    admissibleUpperBound 3 2 counterexampleS32 counterexampleT32 = -1 := by
  simp only [admissibleUpperBound_def, counterexampleS32, counterexampleT32,
    staircaseOfFn_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

private lemma card_staircaseTableau_three_two : Fintype.card (StaircaseTableau 3 2) = 27 := by
  rw [Fintype.card_congr (staircaseTableauTwoEquiv 3), Fintype.card_sigma]; decide

/-- At `p = 3`, `|T_2|^2 * 3 = 2187`. -/
theorem card_staircaseTableau_three_two_sq_mul :
    Fintype.card (StaircaseTableau 3 2) ^ 2 * 3 = 2187 := by
  rw [card_staircaseTableau_three_two]; norm_num

/-- At prime `p = 3` and `n = 3`, the exact number of `3`-admissible triples is `2196`. -/
theorem card_admissibleTriple_three_three : Fintype.card (AdmissibleTriple 3 3) = 2196 := by
  apply Nat.cast_injective (R := ℤ)
  rw [card_admissibleTriple_eq_sum_toNat]; push_cast
  have hsplit :
      (∑ S : StaircaseTableau 3 2,
          ∑ T : StaircaseTableau 3 2, ((admissibleUpperBound 3 2 S T).toNat : ℤ)) =
        (∑ S : StaircaseTableau 3 2, ∑ T : StaircaseTableau 3 2, admissibleUpperBound 3 2 S T) +
          ∑ S : StaircaseTableau 3 2,
            ∑ T : StaircaseTableau 3 2, ((-admissibleUpperBound 3 2 S T).toNat : ℤ) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by omega
  rw [hsplit, sum_admissibleUpperBound_eq 3 3]
  have hbase : (Fintype.card (StaircaseTableau 3 2) : ℤ) ^ 2 * 3 = 2187 := by
    exact_mod_cast card_staircaseTableau_three_two_sq_mul
  have hdefect :
      (∑ S : StaircaseTableau 3 2,
          ∑ T : StaircaseTableau 3 2, ((-admissibleUpperBound 3 2 S T).toNat : ℤ)) = 9 := by
    rw [Fintype.sum_equiv (staircaseTableauTwoEquiv 3) _
      (fun x : StaircaseTwoParam 3 ↦
        ∑ y : StaircaseTwoParam 3,
          ((-(3 + ((y.1.1.1 + y.2.1) - (x.1.1.1 + x.2.1)))).toNat : ℤ)) ?_]
    · have hpoint : ∀ x y : StaircaseTwoParam 3,
          ((-(3 + ((y.1.1.1 + y.2.1) - (x.1.1.1 + x.2.1)))).toNat : ℤ) =
            (if x.1.1.1 + x.2.1 = 6 then (1 : ℤ) else 0) *
              (if y.1.1.1 + y.2.1 = 2 then (1 : ℤ) else 0) := by
        intro x y
        have := Finset.mem_Icc.mp x.1.1.2; have := Finset.mem_Icc.mp x.1.2.2
        have := Finset.mem_Icc.mp x.2.2; have := Finset.mem_Icc.mp y.1.1.2
        have := Finset.mem_Icc.mp y.1.2.2; have := Finset.mem_Icc.mp y.2.2
        split_ifs <;> omega
      simp_rw [hpoint, ← Finset.mul_sum, ← Finset.sum_mul]
      have hx : (∑ x : StaircaseTwoParam 3, if x.1.1.1 + x.2.1 = 6 then (1 : ℤ) else 0) = 3 := by
        decide
      have hy : (∑ y : StaircaseTwoParam 3, if y.1.1.1 + y.2.1 = 2 then (1 : ℤ) else 0) = 3 := by
        decide
      rw [hx, hy]; norm_num
    · intro S
      refine Fintype.sum_equiv (staircaseTableauTwoEquiv 3) _ _ fun T ↦ ?_
      have hEq : -admissibleUpperBound 3 2 S T =
          -(3 + ((T.1 0 0 + T.1 1 0) - (S.1 0 0 + S.1 1 0))) := by
        simp only [admissibleUpperBound_def, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, zero_add]
        ring
      change ((-admissibleUpperBound 3 2 S T).toNat : ℤ) =
        ((-(3 + ((T.1 0 0 + T.1 1 0) - (S.1 0 0 + S.1 1 0)))).toNat : ℤ)
      rw [hEq]
  change (Fintype.card (StaircaseTableau 3 2) : ℤ) ^ 2 * 3 + _ = (2196 : ℤ)
  rw [hbase, hdefect]; norm_num

/-- Counterexample at prime `p = 3` and `n = 3`: `|AdmissibleTriple 3 3| ≠ |T_2|^2 * 3`. -/
theorem card_admissibleTriple_three_three_ne :
    Fintype.card (AdmissibleTriple 3 3) ≠ Fintype.card (StaircaseTableau 3 2) ^ 2 * 3 := by
  rw [card_admissibleTriple_three_three, card_staircaseTableau_three_two_sq_mul]; decide

/-- Concrete staircase tableau `S ∈ T_3` at `p = 2` with rows `[1, 2, 2]`, `[1, 2]`, and `[4]`. -/
def counterexampleS23 : StaircaseTableau 2 3 :=
  ⟨staircaseOfFn 3 fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 2 | 1, 0 => 1 | 1, 1 => 2 | 2, 0 => 4 | _, _ => 0,
    isStaircaseTableau_three_of_fn _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete staircase tableau `T ∈ T_3` at `p = 2` with all active entries equal to `1`. -/
def counterexampleT23 : StaircaseTableau 2 3 :=
  ⟨staircaseOfFn 3 fun _ _ ↦ 1,
    isStaircaseTableau_three_of_fn _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Counterexample at prime `p = 2` and `n = 4`: `|AdmissibleTriple 2 4| ≠ |T_3|^2 * 2`. -/
theorem card_admissibleTriple_two_four_ne :
    Fintype.card (AdmissibleTriple 2 4) ≠ Fintype.card (StaircaseTableau 2 3) ^ 2 * 2 := by
  rw [Ne, card_admissibleTriple_eq_iff]; intro hall
  have h : 0 ≤ admissibleUpperBound 2 3 counterexampleS23 counterexampleT23 :=
    hall counterexampleS23 counterexampleT23
  have hneg : admissibleUpperBound 2 3 counterexampleS23 counterexampleT23 = -1 := by
    simp only [admissibleUpperBound_def, counterexampleS23, counterexampleT23,
      staircaseOfFn_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  omega

/-- There exist a prime `p` and `n ≥ 1` with `|AdmissibleTriple p n| ≠ |T_{n-1}|^2 * p`. -/
theorem exists_prime_card_admissibleTriple_ne :
    ∃ p n : ℕ, Nat.Prime p ∧ 1 ≤ n ∧
      Fintype.card (AdmissibleTriple p n) ≠ Fintype.card (StaircaseTableau p (n - 1)) ^ 2 * p :=
  ⟨3, 3, by decide, by decide, card_admissibleTriple_three_three_ne⟩

/-! ### 5. Universal prime refutation at `n = 4` for all `p ≥ 2` -/

/-- Parametric staircase tableau `S ∈ T_3` for `p ≥ 2` with rows `[1, 1, p]`, `[1, 2*p - 1]`, and
`[3*p - 2]`. -/
def counterexampleS3OfGeTwo (p : ℕ) (hp : 2 ≤ p) : StaircaseTableau p 3 :=
  ⟨staircaseOfFn 3 fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => (p : ℤ)
      | 1, 0 => 1 | 1, 1 => 2 * (p : ℤ) - 1
      | 2, 0 => 3 * (p : ℤ) - 2
      | _, _ => 0,
    isStaircaseTableau_three_of_fn _
      (by simp only; omega) (by simp only; omega) (by simp only; omega)
      (by simp only; omega) (by simp only; omega) (by simp only; omega)⟩

/-- Constant-`1` staircase tableau `T ∈ T_3` for `1 ≤ p`. -/
def counterexampleT3OfGeTwo (p : ℕ) (hp : 1 ≤ p) : StaircaseTableau p 3 :=
  ⟨staircaseOfFn 3 fun _ _ ↦ 1,
    isStaircaseTableau_three_of_fn _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- For every `p ≥ 2`, `admissibleUpperBound p 3` on `(counterexampleS3OfGeTwo,
counterexampleT3OfGeTwo)` equals `3 - 2 * p < 0`. -/
theorem admissibleUpperBound_counterexample3OfGeTwo (p : ℕ) (hp : 2 ≤ p) :
    admissibleUpperBound p 3 (counterexampleS3OfGeTwo p hp)
      (counterexampleT3OfGeTwo p (by omega)) = 3 - 2 * (p : ℤ) := by
  simp only [admissibleUpperBound_def, counterexampleS3OfGeTwo, counterexampleT3OfGeTwo,
    staircaseOfFn_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  split_ifs <;> omega

/-- Universal refutation at `n = 4`: for every integer `p ≥ 2`,
`|AdmissibleTriple p 4| ≠ |T_3|^2 * p`. -/
theorem forall_ge_two_card_admissibleTriple_four_ne :
    ∀ p : ℕ, 2 ≤ p →
      Fintype.card (AdmissibleTriple p 4) ≠ Fintype.card (StaircaseTableau p 3) ^ 2 * p := by
  intro p hp
  rw [Ne, card_admissibleTriple_eq_iff]; intro hall
  have h : 0 ≤ admissibleUpperBound p 3 (counterexampleS3OfGeTwo p hp)
      (counterexampleT3OfGeTwo p (by omega)) :=
    hall (counterexampleS3OfGeTwo p hp) (counterexampleT3OfGeTwo p (by omega))
  rw [admissibleUpperBound_counterexample3OfGeTwo p hp] at h
  omega

/-- Universal prime refutation: for every prime `p`, there exists `n ≥ 1` (`n = 4`) such that
`|AdmissibleTriple p n| ≠ |T_{n-1}|^2 * p`. -/
theorem forall_prime_exists_card_admissibleTriple_ne :
    ∀ p : ℕ, p.Prime →
      ∃ n : ℕ, 1 ≤ n ∧
        Fintype.card (AdmissibleTriple p n) ≠ Fintype.card (StaircaseTableau p (n - 1)) ^ 2 * p :=
  fun p hp ↦ ⟨4, by omega, forall_ge_two_card_admissibleTriple_four_ne p hp.two_le⟩

/-- Non-vacuity witness for the standing and local hypotheses of Lemma 2.5 (`p` prime, `1 ≤ n`,
and `StaircaseTableau p (n - 1)` nonempty). -/
theorem lemma_num_admiss_hyps_nonempty :
    ∃ p n : ℕ, p.Prime ∧ 1 ≤ n ∧ Nonempty (StaircaseTableau p (n - 1)) :=
  ⟨3, 3, Nat.prime_three, by decide, ⟨counterexampleS32⟩⟩

end Papers.arxiv_2106_06084
end
